/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerCubicGradientDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassGradientChart

/-!
# CMP 102b P5c on the first domain for every chart, at (0.4), at every step and at the Lie mean

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, (91)–(96) (D.md:117–153): the derivative of the cubic part of the
action at `Z = A′ − H D(A′)`, per link, for the plaquette set `P_in(Ω₀)` of the first domain (all
four corners in `Ω₀ = Ω 0`, the weight of the split), with the boundary term of the stencil bound.
The present statement (`exists_norm_deriv_flatCubic_halfSum_towerFlat_le_of_domain`) takes its
constants from the (0.4) chart, existential after the algebra, under the guard `2 (R + 1) ≤ L N`.
Here it is stated for every chart: every `Φ` with the fields (1)–(2) of the bundle
`IsLayeredChart Φ H ρ M η` reviewed by RV89, `D = linearizingMap (Φ - Φ′(0)) H`, through P5a for
every chart (`exists_norm_sub_towerFlatVariationalH_linearizingMap_le_of_isLayeredChart`): with
`K = 24 M / ρ²`, `a = min (ρ / 8) (1 / (4 K η + 1))` and `B = B_H · 2 K`, the constant is
`C = 8 (d − 1)(1 + B a)² (20 L³ + 2 L⁴) + 48 d (1 + B a)² L²`, explicit in `d`, `L` and
`(ρ, M, η)`; `B_H` and `ϱ₀` are chosen before the algebra and the chart; no volume bound (at (0.4)
the guard is used by T1 of that chart only). At an instance the constants are WEAKER THAN THE
PRINT: S4 COMPILED AT A FIXED GROUP (a READING); PART against "depend on d and L only". The
boundary rows of the print's integration by parts in (93) are treated as in the present statement
(its FILLED label is an earlier round's, under review; nothing new is FILLED here). ALTERNATIVE
PROOF, as the present statement (one stencil bound for the whole cubic force, by polarisation).

* `exists_norm_deriv_flatCubic_halfSum_le_of_domain_of_isLayeredChart` (P5c on the first domain for
  every chart, a REDUCTION to T1, premise `IsLayeredChart`);
* `exists_norm_deriv_flatCubic_halfSum_towerFlat_le_of_domain_via_isLayeredChart`: the present
  statement re-derived as the instance at the (0.4) chart (a duplicate by statement, for the
  collapse queue);
* `exists_norm_deriv_flatCubic_halfSum_le_of_domain_towerStepUnits`: the instance at every
  normalised step with the bundle `IsStepChart L M₀ S r₀ B₀`, uniformly at `(r₀, B₀)`, on every
  tower `M₀ ≤ N`;
* `exists_norm_deriv_flatCubic_halfSum_le_of_domain_lieMean_separated`: the instance at the Lie
  mean `𝓜` (`M₀ = 3`, LABEL 6) on a domain sequence with a non-vacuous separation whose first
  domain is a nonempty proper subset of the torus.
-/

@[expose] public section

open NormedSpace

universe uA

namespace LatticeGauge

section Uniform

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **CMP 102b P5c on the first domain for every chart, with its boundary term** ((91)–(96),
D.md:117–153; at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form
is owed; uniformity in `N`, `K`, `Ω` is not asserted here: the chart constants are bound after the
tower). A REDUCTION to T1: the premise is `IsLayeredChart Φ H ρ M η` (every `Φ` with the fields
(1)–(2) of the bundle reviewed by RV89; for the (0.4) chart it is
`isLayeredChart_structureNewCoordC`, for a step with the bundle
`isLayeredChart_towerStepUnits_of_le`). There are `B_H ≥ 0` and `ϱ₀`, depending on `d` and `L ≥ 2`
only (chosen before the algebra and the chart), such that for every finite-dimensional C⋆-algebra,
every tower (no volume bound), every depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete
axial order and every such `Φ`, with `K = 24 M / ρ²`, `a = min (ρ / 8) (1 / (4 K η + 1))`,
`B = B_H · 2 K`, every `A′` of the ball (77) (layered norm `< a`, `‖A′‖ ≤ r`, first differences of
`A′` at most `r ℓ⁻²`; hypotheses of the source), `Z = A′ − H D(A′)`
(`D = linearizingMap (Φ - Φ′(0)) H`), the plaquette set `P` of the first domain (`p ∈ P ↔` the four
corners of `p` lie in `Ω₀ = Ω 0`), every tracial `τ` with `τ (u⋆) = (τ u)⋆`, link `b` and `z`:
`‖d/dt F_P(Z + t z δ_b)|₀‖ ≤ ‖τ‖ C r² ℓ(b)^{-3} ‖z‖`,
`C = 8 (d − 1)(1 + B a)² (20 L³ + 2 L⁴) + 48 d (1 + B a)² L²`: the print's `O(1) ε₃² (L^j η)^{-3}`
with `ε₃ ↦ r`, `L^j η ↦ ℓ(b)`. The proof of the present statement with P5a for every chart: an
interior row has no boundary term, a boundary row lies in the outer layer, where `ℓ(b) = 1`.
ALTERNATIVE PROOF (one stencil bound by polarisation). -/
theorem exists_norm_deriv_flatCubic_halfSum_le_of_domain_of_isLayeredChart [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ BH ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (A : Type uA) [CStarAlgebra A] [FiniteDimensional ℂ A] (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Φ : ScaledSup (layerCurlScaling A L K N Ω) →
          (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (ρ M η : ℝ),
        IsLayeredChart Φ (towerFlatVariationalH A L K N Ω o) ρ M η →
      ∀ a B : ℝ, a = min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) →
        B = BH * (2 * (24 * M / ρ ^ 2)) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
          Z = ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
            (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o)
              A')) →
        ∀ P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι),
          (∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆
            (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))) →
        ∀ τ : A →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) → (∀ u, τ (star u) = star (τ u)) →
        ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (z : A),
          ‖deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
              (τ (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).map (Complex.I • ·)) -
                List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).map (Complex.I • ·))) +
              τ (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) -
                List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).reverse.map ((-Complex.I) • ·))))) 0‖ ≤
            ‖τ‖ * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (1 + B * a) ^ 2 *
              (20 * (L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 4) +
              48 * (Fintype.card ι : ℝ) * (1 + B * a) ^ 2 * (L : ℝ) ^ 2) * r ^ 2 *
              (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ * ‖z‖ := by
  obtain ⟨BH, hBH, ϱ₀, H⟩ :=
    exists_norm_sub_towerFlatVariationalH_linearizingMap_le_of_isLayeredChart (ι := ι) (L := L) hL
  refine ⟨BH, hBH, max ϱ₀ 2, fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' Φ ρ M η hch a B ha' hB'
    A' hA' r hr hgrad Z hZ P hP τ hτ hτs b z ↦ ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hch.norm_le 0 (Metric.mem_ball_self hch.pos))
  have hη : 0 ≤ η := (norm_nonneg _).trans hch.norm_H_le
  have hρ := hch.pos
  have ha : 0 < a := by
    rw [ha']
    exact lt_min (by linarith) (by positivity)
  have hB : 0 ≤ B := by
    rw [hB']
    positivity
  have hA'a : ‖A'‖ < min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) := by
    rw [← ha']
    exact hA'
  have hY0 : 0 ≤ 1 + B * a := by positivity
  obtain ⟨x, μ⟩ := b
  have hϱ0 : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : 2 ≤ ϱ := (le_max_right ϱ₀ 2).trans hϱ
  have hϱ1 : 1 < ϱ := by linarith
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
  have hL1 : 1 ≤ L := by omega
  have hBA : 1 + B * ‖A'‖ ≤ 1 + B * a := by linarith [mul_le_mul_of_nonneg_left hA'.le hB]
  have hA2 : ‖A'‖ ^ 2 ≤ a * r := by
    rw [pow_two]
    exact mul_le_mul hA'.le hr (norm_nonneg _) ha.le
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (Multiscale.layerScale L K Ω x)⁻¹ := ⟨_, rfl⟩
  have hℓx : 1 ≤ Multiscale.layerScale L K Ω x :=
    Multiscale.one_le_layerScale (by have := NeZero.pos L; omega) _
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact inv_nonneg.2 (by linarith)
  have hs1 : s ≤ 1 := by
    rw [hs]
    exact inv_le_one_of_one_le₀ hℓx
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc =
      (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (1 + B * a) ^ 2 * (20 * (L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 4) +
    48 * (Fintype.card ι : ℝ) * (1 + B * a) ^ 2 * (L : ℝ) ^ 2) := ⟨_, rfl⟩
  rw [← hCc]
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (1 + B * a) * r * L * s := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (1 + B * a) * r * L ^ 2 * s ^ 2 := ⟨_, rfl⟩
  have hsc : ∀ y, Multiscale.layerScale L K Ω x ≤ L * Multiscale.layerScale L K Ω y →
      0 ≤ (Multiscale.layerScale L K Ω y)⁻¹ ∧ (Multiscale.layerScale L K Ω y)⁻¹ ≤ L * s := by
    intro y h2
    have hℓy : 0 < Multiscale.layerScale L K Ω y := by
      have : 1 ≤ Multiscale.layerScale L K Ω y :=
        Multiscale.one_le_layerScale (by have := NeZero.pos L; omega) _
      linarith
    refine ⟨inv_nonneg.2 hℓy.le, ?_⟩
    rw [hs, ← div_eq_mul_inv, le_div_iff₀ (by linarith)]
    calc (Multiscale.layerScale L K Ω y)⁻¹ * Multiscale.layerScale L K Ω x
        ≤ (Multiscale.layerScale L K Ω y)⁻¹ * (L * Multiscale.layerScale L K Ω y) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hℓy.le)
      _ = L := by rw [mul_comm (L : ℝ), ← mul_assoc, inv_mul_cancel₀ hℓy.ne', one_mul]
  have hlink : ∀ y, Multiscale.layerScale L K Ω x ≤ L * Multiscale.layerScale L K Ω y →
      ∀ β, ‖Z ⟨y, β⟩‖ ≤ α := by
    intro y hy β
    have h1 := (H ϱ hϱ0 A N K Mc Ω hΩ o ho ho' Φ ρ M η hch A' hA'a y β β).1
    rw [← hB', ← hZ] at h1
    have hc : (1 + B * ‖A'‖) * ‖A'‖ ≤ (1 + B * a) * r := mul_le_mul hBA hr (norm_nonneg _) hY0
    calc ‖Z ⟨y, β⟩‖ ≤ (1 + B * ‖A'‖) * ‖A'‖ * (Multiscale.layerScale L K Ω y)⁻¹ := h1
      _ ≤ (1 + B * a) * r * (L * s) :=
          mul_le_mul hc (hsc y hy).2 (hsc y hy).1 (mul_nonneg hY0 hr0)
      _ = α := by rw [hα]; ring
  have hgr : ∀ y, Multiscale.layerScale L K Ω x ≤ L * Multiscale.layerScale L K Ω y →
      ∀ α' β, ‖Z ⟨y + Pi.single α' 1, β⟩ - Z ⟨y, β⟩‖ ≤ γ := by
    intro y hy α' β
    have h2 := (H ϱ hϱ0 A N K Mc Ω hΩ o ho ho' Φ ρ M η hch A' hA'a y β α').2
    rw [← hB', ← hZ] at h2
    have hℓ2 : 0 ≤ (Multiscale.layerScale L K Ω y ^ 2)⁻¹ := by
      rw [← inv_pow]
      exact pow_nonneg (hsc y hy).1 2
    calc ‖Z ⟨y + Pi.single α' 1, β⟩ - Z ⟨y, β⟩‖
        ≤ ‖ScaledSup.toFun A' ⟨y + Pi.single α' 1, β⟩ - ScaledSup.toFun A' ⟨y, β⟩‖ +
          B * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω y ^ 2)⁻¹ := h2
      _ ≤ r * (Multiscale.layerScale L K Ω y ^ 2)⁻¹ +
          B * (a * r) * (Multiscale.layerScale L K Ω y ^ 2)⁻¹ :=
          add_le_add (hgrad y α' β)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 hB) hℓ2)
      _ = (1 + B * a) * r * ((Multiscale.layerScale L K Ω y)⁻¹) ^ 2 := by
          rw [inv_pow]
          ring
      _ ≤ (1 + B * a) * r * (L * s) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hsc y hy).1 (hsc y hy).2 2)
            (mul_nonneg hY0 hr0)
      _ = γ := by rw [hγ]; ring
  have hx0 : Multiscale.layerScale L K Ω x ≤ L * Multiscale.layerScale L K Ω x :=
    le_mul_of_one_le_left (by linarith) (by exact_mod_cast hL1)
  have hst := norm_deriv_sum_halfSum_flatCubicTerm_single_le_of_stencil
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
    (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) τ hτ hτs P Z x μ
    (a := α) (g := γ) (δ := 0)
    (by rw [hα]; positivity) (by rw [hγ]; positivity) le_rfl
    (fun p _ hb l hl ↦ hlink l.site
      (TruncatedResponseTower.srcScale_le_mul_of_mem_pathLinks_squareWord
        (hΩ.toTruncatedResponseTower hϱ1) hL p hl hb) l.dir)
    (fun p _ hb ↦ by
      have hm : (⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ∈
          pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p) := by
        rw [pathLinks_squareWord]
        simp
      have hp : Multiscale.layerScale L K Ω x ≤ L * Multiscale.layerScale L K Ω p.site :=
        (hΩ.toTruncatedResponseTower hϱ1).srcScale_le_mul_of_mem_pathLinks_squareWord hL p hm hb
      simp only [Pi.one_apply, unitaryConj_one_apply]
      exact ⟨hgr _ hp _ _, hgr _ hp _ _⟩)
    (fun p _ _ ↦ by simp [plaquetteHolonomy, squareHolonomy])
    (fun ν _ ↦ by
      have hd2 : torusDist (x - Pi.single ν 1) x ≤ 2 := by
        have h := torusDist_add_single_le (x - Pi.single ν 1) ν
        rw [sub_add_cancel] at h
        linarith
      have hd : Multiscale.layerScale L K Ω x ≤
          L * Multiscale.layerScale L K Ω (x - Pi.single ν 1) :=
        Multiscale.layerScale_le_mul hL1
          ((hΩ.toTruncatedResponseTower hϱ1).layer_le_add_one_of_torusDist_le_two hL hd2)
      have g4 := hgr _ hd ν μ
      have g5 := hgr _ hd ν ν
      rw [sub_add_cancel] at g4 g5
      simp only [Pi.one_apply, unitaryConj_one_apply]
      exact ⟨hlink _ hx0 _, hlink _ hx0 _, hlink _ hd _, hlink _ hd _, hgr _ hx0 _ _,
        hgr _ hx0 _ _, hgr _ hd _ _, g4, g5⟩)
    z
  refine hst.trans ?_
  have hτz : 0 ≤ ‖τ‖ * ‖z‖ := by positivity
  have hq : 0 ≤ (1 + B * a) * r := mul_nonneg hY0 hr0
  rcases hΩ.forall_mem_or_layer_eq_zero hϱ2 hP ⟨x, μ⟩ with hint | h0
  · -- an interior row: no boundary term
    have key : ∀ β : ℝ, β = 0 → 8 * ‖τ‖ * ‖z‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) *
        (20 * α * γ + 2 * γ ^ 2 + 32 * 0 * α ^ 2) + 6 * α ^ 2 * β) ≤
        ‖τ‖ * Cc * r ^ 2 * (Multiscale.layerScale L K Ω x ^ 3)⁻¹ * ‖z‖ := by
      intro β hβ0
      have hs3 : (Multiscale.layerScale L K Ω x ^ 3)⁻¹ = s ^ 3 := by rw [hs, inv_pow]
      rw [hβ0, hs3]
      have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs1
      have hpos : 0 ≤ 16 * (‖τ‖ * ‖z‖) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + B * a) * r) ^ 2 *
          (L : ℝ) ^ 4 * s ^ 3 * (1 - s) +
          48 * (‖τ‖ * ‖z‖) * (Fintype.card ι : ℝ) * ((1 + B * a) * r) ^ 2 * (L : ℝ) ^ 2 *
            s ^ 3 := by
        positivity
      calc _ = ‖τ‖ * Cc * r ^ 2 * s ^ 3 * ‖z‖ -
          (16 * (‖τ‖ * ‖z‖) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + B * a) * r) ^ 2 *
            (L : ℝ) ^ 4 * s ^ 3 * (1 - s) +
            48 * (‖τ‖ * ‖z‖) * (Fintype.card ι : ℝ) * ((1 + B * a) * r) ^ 2 *
              (L : ℝ) ^ 2 * s ^ 3) := by
            rw [hCc, hα, hγ]
            ring
        _ ≤ _ := sub_le_self _ hpos
    exact key _ (Finset.sum_eq_zero fun ν _ ↦ by
      rw [symmPlaquette_indicator_eq_of_forall_mem _ hint ν, sub_self, abs_zero])
  · -- a boundary row lies in the outer layer
    have hℓ1 : Multiscale.layerScale L K Ω x = 1 := by
      unfold Multiscale.layerScale
      rw [show Multiscale.layer K Ω x = 0 from h0, pow_zero]
    have hs1' : s = 1 := by rw [hs, hℓ1, inv_one]
    have key : ∀ β : ℝ, β ≤ (Fintype.card ι : ℝ) → 8 * ‖τ‖ * ‖z‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) *
        (20 * α * γ + 2 * γ ^ 2 + 32 * 0 * α ^ 2) + 6 * α ^ 2 * β) ≤
        ‖τ‖ * Cc * r ^ 2 * (Multiscale.layerScale L K Ω x ^ 3)⁻¹ * ‖z‖ := by
      intro β hβ
      rw [hℓ1]
      calc _ ≤ 8 * ‖τ‖ * ‖z‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) *
            (20 * α * γ + 2 * γ ^ 2 + 32 * 0 * α ^ 2) + 6 * α ^ 2 * (Fintype.card ι : ℝ)) := by
            gcongr
        _ = _ := by
            rw [hCc, hα, hγ, hs1']
            ring
    have hIcc : ∀ (y : ι → ZMod (towerSize L N K)) (ν : ι),
        symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) y μ ν ∈ Set.Icc (0 : ℝ) 1 :=
      fun y ν ↦ symmPlaquette_indicator_mem_Icc P y μ ν
    have habs : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → |u - v| ≤ 1 :=
      fun u v hu hv ↦ by
        rw [abs_le]
        constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    refine key _ ((Finset.sum_le_sum fun ν _ ↦
      habs _ _ (hIcc _ ν) (hIcc _ ν)).trans_eq ?_)
    simp

end Uniform

section Instance

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **CMP 102b P5c on the first domain at the (0.4) chart, as an instance of P5c on the first
domain for every chart** (at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed): the statement of
`exists_norm_deriv_flatCubic_halfSum_towerFlat_le_of_domain`, re-derived from
`exists_norm_deriv_flatCubic_halfSum_le_of_domain_of_isLayeredChart` at T1 of the (0.4) chart
(`isLayeredChart_structureNewCoordC`, which uses the guard `2 (R + 1) ≤ L N`). A duplicate by
statement (collapse queue). WEAKER THAN THE PRINT IN THE CONSTANTS: S4 COMPILED AT A FIXED GROUP
(a READING); PART against "depend on d and L only". -/
theorem exists_norm_deriv_flatCubic_halfSum_towerFlat_le_of_domain_via_isLayeredChart
    [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
          Z = ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
            (towerFlatLinearizingMap A L K N Ω o A')) →
        ∀ P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι),
          (∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆
            (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))) →
        ∀ τ : A →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) → (∀ u, τ (star u) = star (τ u)) →
        ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (z : A),
          ‖deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
              (τ (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).map (Complex.I • ·)) -
                List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).map (Complex.I • ·))) +
              τ (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) -
                List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).reverse.map ((-Complex.I) • ·))))) 0‖ ≤
            ‖τ‖ * C * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ * ‖z‖ := by
  obtain ⟨BH, hBH, ϱ₀, H⟩ :=
    exists_norm_deriv_flatCubic_halfSum_le_of_domain_of_isLayeredChart (ι := ι) (L := L) hL
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱc, Hc⟩ := isLayeredChart_structureNewCoordC (ι := ι) A L hL
  have ha : 0 < min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) :=
    lt_min (by linarith) (by positivity)
  have hB₁ : 0 ≤ BH * (2 * (24 * M / ρ ^ 2)) := by positivity
  refine ⟨min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)), ha,
    8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (1 + BH * (2 * (24 * M / ρ ^ 2)) *
      min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))) ^ 2 *
      (20 * (L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 4) +
    48 * (Fintype.card ι : ℝ) * (1 + BH * (2 * (24 * M / ρ ^ 2)) *
      min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))) ^ 2 * (L : ℝ) ^ 2, by positivity,
    max ϱ₀ ϱc, fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' r hr hgrad Z hZ P hP τ hτ hτs b z ↦ ?_⟩
  have hch := (Hc ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho').1
  exact H ϱ ((le_max_left _ _).trans hϱ) A N K Mc Ω hΩ o ho ho' _ ρ M η hch _ _ rfl rfl
    A' hA' r hr hgrad Z hZ P hP τ hτ hτs b z

variable (A L) in
/-- **CMP 102b P5c on the first domain at every step with the bundle** (at the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed). WEAKER THAN THE PRINT IN
THE CONSTANTS: S4 COMPILED AT A FIXED GROUP (a READING); PART against "depend on d and L only":
`a`, `C`, `ϱ₀` depend on `d`, `L ≥ 2`, the bundle constants `(r₀, B₀)` and the algebra `A`
(through T1, `isLayeredChart_towerStepUnits_of_le`). Uniformly over every normalised step `S` with
`IsStepChart L M₀ S r₀ B₀` (every `M₀`), every tower `M₀ ≤ N` (no guard `2 (R + 1) ≤ L N`), every
depth, domain sequence with `ϱ ≥ ϱ₀` and complete axial order: with `Φ` the retained rows of the
composite of `S`, `D = linearizingMap (Φ - Φ′(0)) H` (`H` the flat `H`, the same for every step),
`Z = A′ − H D(A′)` and `P` the plaquettes of the first domain, on the ball (77) the derivative of
the flat cubic over `P` in the direction `z δ_b` is at most `‖τ‖ C r² ℓ(b)^{-3} ‖z‖`. The instance
of `exists_norm_deriv_flatCubic_halfSum_le_of_domain_of_isLayeredChart` (a REDUCTION to T1) at T1
for a variable step: `C = 8 (d − 1)(1 + B a)² (20 L³ + 2 L⁴) + 48 d (1 + B a)² L²`,
`a = min (ρ / 8) (1 / (4 K η + 1))`, `B = B_H · 2 K`, `K = 24 M / ρ²`, `(ρ, M, η)` the constants
of T1. A member of `IsBlockAverage` enters through the step of `IsBlockAverage.exists_isStepChart`
(LABEL 6, a READING). -/
theorem exists_norm_deriv_flatCubic_halfSum_le_of_domain_towerStepUnits [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) {r₀ B₀ : ℝ} (hr₀ : 0 < r₀) (hB₀ : 0 ≤ B₀) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ (M₀ : ℕ)
      (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ),
      IsStepChart L M₀ S r₀ B₀ → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ Φ : ScaledSup (layerCurlScaling A L K N Ω) →
            (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
          Φ = (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
              (c : retainedBonds L N K Ω j) ↦ -(Complex.I • localLog ℂ A
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
          Z = ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
            (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o)
              A')) →
        ∀ P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι),
          (∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆
            (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))) →
        ∀ τ : A →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) → (∀ u, τ (star u) = star (τ u)) →
        ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (z : A),
          ‖deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
              (τ (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).map (Complex.I • ·)) -
                List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).map (Complex.I • ·))) +
              τ (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) -
                List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).reverse.map ((-Complex.I) • ·))))) 0‖ ≤
            ‖τ‖ * C * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ * ‖z‖ := by
  obtain ⟨BH, hBH, ϱ₀, H⟩ :=
    exists_norm_deriv_flatCubic_halfSum_le_of_domain_of_isLayeredChart (ι := ι) (L := L) hL
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱc, Hc⟩ :=
    isLayeredChart_towerStepUnits_of_le (ι := ι) A L hL hr₀ hB₀
  have ha : 0 < min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) :=
    lt_min (by linarith) (by positivity)
  have hB₁ : 0 ≤ BH * (2 * (24 * M / ρ ^ 2)) := by positivity
  refine ⟨min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)), ha,
    8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (1 + BH * (2 * (24 * M / ρ ^ 2)) *
      min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))) ^ 2 *
      (20 * (L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 4) +
    48 * (Fintype.card ι : ℝ) * (1 + BH * (2 * (24 * M / ρ ^ 2)) *
      min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))) ^ 2 * (L : ℝ) ^ 2, by positivity,
    max ϱ₀ ϱc, fun M₀ S hS ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' Φ hΦ
      A' hA' r hr hgrad Z hZ P hP τ hτ hτs b z ↦ ?_⟩
  subst hΦ
  exact H ϱ ((le_max_left _ _).trans hϱ) A N K Mc Ω hΩ o ho ho' _ ρ M η
    (Hc M₀ S hS ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho') _ _ rfl rfl
    A' hA' r hr hgrad Z hZ P hP τ hτ hτs b z

end Instance

section Member

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

/-- **Witness at the Lie mean `𝓜` of CMP 109 (0.10), a member that is not the (0.4) average, on a
proper first domain** (at a threshold `ω` of `IsLieMeanThreshold`, which exists at every rank
`n ≥ 1`: `isLieMeanThreshold_of_lt`; `M₀ = 3`; at the flat background (U₀ = 1), the §F use of
CMP 102b; the regular-background form is owed): P5c on the first domain TRANSFERRED to the member
`lieMeanExtendedBlockAverageMap ω L`, for one step `S` with the bundle and the agreement clause
(CMP 98 (63), (89) with `𝓜` in place of the printed average; a READING, not a printed object;
LABEL 6), on the domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` for EVERY
`ϱ ≥ ϱ₀` (depth `1`, a site outside `Ω₀` and a site of `Ω₀ ∖ Ω₁`, so the first domain is a
nonempty proper subset of the torus; a site of `Ω₁`, retained rows on both levels, a complete
axial order; its side `N ≥ 4 d + 7` gives `3 ≤ N`). WHAT IT DOES NOT SHOW: that `S` differs from
a step of (0.4) (not asserted; ruling 38 item 4 of the review RV117); that a boundary row occurs
(inferred from the proper first domain, not compiled); that the bound is attained. The constants
are those of the step form: S4 COMPILED AT A FIXED GROUP (a READING); PART against "depend on d
and L only". -/
theorem exists_norm_deriv_flatCubic_halfSum_le_of_domain_lieMean_separated [Nonempty ι] {ω : ℝ}
    (hT : IsLieMeanThreshold ι n L ω) (hL : 2 ≤ L) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r₀ B₀ : ℝ),
      IsStepChart L 3 S r₀ B₀ ∧
      (∃ ρ > 0, ∀ (M : ℕ) [NeZero M], 3 ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((lieMeanExtendedBlockAverageMap ω L M (specialUnitaryField Z hZ htr) c :
                  Matrix.specialUnitaryGroup n ℂ) :
                  Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1))))) ∧
      ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
        ∃ N : ℕ, ∃ _ : NeZero N, ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 3 ≤ N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
          ∀ Φ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) →
              (j : Fin (1 + 1)) → retainedBonds L N 1 Ω j → Matrix n n ℂ,
            Φ = (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω)) (j : Fin (1 + 1))
                (c : retainedBonds L N 1 Ω j) ↦ -(Complex.I • localLog ℂ (Matrix n n ℂ)
                  (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) →
          ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω), ‖A'‖ < a →
          ∀ r : ℝ, ‖A'‖ ≤ r →
          (∀ (x : ι → ZMod (towerSize L N 1)) (μ ν : ι),
            ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
              r * (Multiscale.layerScale L 1 Ω x ^ 2)⁻¹) →
          ∀ Z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → (Matrix n n ℂ),
            Z = ScaledSup.toFun (A' - towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
              (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                (towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o)
                A')) →
          ∀ P : Finset (LatticePlaquette (ι → ZMod (towerSize L N 1)) ι),
            (∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆
              (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))) →
          ∀ τ : Matrix n n ℂ →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) →
            (∀ u, τ (star u) = star (τ u)) →
          ∀ (b : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (z : Matrix n n ℂ),
            ‖deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
                (τ (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1)
                    (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix n n ℂ))
                    (Z + t • (Pi.single b z :
                      LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix n n ℂ))
                    p.site (squareWord p)).map (Complex.I • ·)) -
                  List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1)
                    (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix n n ℂ))
                    (Z + t • (Pi.single b z :
                      LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix n n ℂ))
                    p.site (squareWord p)).map (Complex.I • ·))) +
                τ (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1)
                    (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix n n ℂ))
                    (Z + t • (Pi.single b z :
                      LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix n n ℂ))
                    p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) -
                  List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1)
                    (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix n n ℂ))
                    (Z + t • (Pi.single b z :
                      LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix n n ℂ))
                    p.site (squareWord p)).reverse.map ((-Complex.I) • ·))))) 0‖ ≤
              ‖τ‖ * C * r ^ 2 * (Multiscale.layerScale L 1 Ω b.site ^ 3)⁻¹ * ‖z‖ := by
  obtain ⟨S, r₀, B₀, hS, hag⟩ :=
    (isBlockAverage_lieMeanExtendedBlockAverageMap hT).exists_isStepChart
  have hr₀ := hS.pos
  have hB₀ : 0 ≤ B₀ := by
    obtain ⟨M, hM⟩ : ∃ M : ℕ, 3 ≤ M ∧ 0 < M := ⟨4, by omega, by omega⟩
    have : NeZero M := ⟨hM.2.ne'⟩
    exact nonneg_of_forall_mem_ball_zero hr₀ (hS.norm_le M hM.1)
  obtain ⟨a, ha, C, hC, ϱ₁, H⟩ :=
    exists_norm_deriv_flatCubic_halfSum_le_of_domain_towerStepUnits (ι := ι) (Matrix n n ℂ) L hL
      hr₀ hB₀
  refine ⟨S, r₀, B₀, hS, hag, a, ha, C, hC, ϱ₁, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  have hN3 : 3 ≤ N := by
    by_contra h
    exact not_two_mul_coarsePlaquetteRadius_add_one_le ι L (by omega) hNg
  exact ⟨N, hN0, Ω, hΩ, hN3, hx, hz, hy, hr0, hr1, o, ho, ho',
    H 3 S hS ϱ hϱ N 1 1 Ω hΩ hN3 o ho ho'⟩

end Member

end LatticeGauge
