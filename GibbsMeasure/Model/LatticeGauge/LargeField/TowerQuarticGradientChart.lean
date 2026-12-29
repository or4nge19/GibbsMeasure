/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerFlatVariationalHGradientChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerQuarticGradient

/-!
# CMP 102b P5b for every chart of the retained rows

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, (90), first line (D.md:107–113): the derivative of the part of
degree `≥ 4` of the plaquette terms at `Z = A′ − H D(A′)`, per link. The present statement of
P5b (`exists_norm_deriv_quarticRemainder_halfSum_towerFlat_le`) takes its constants from the (0.4)
chart, existential after the algebra. Here P5b is stated for EVERY chart `Φ` of the retained rows
(every `Φ` with the fields (1)–(2) of the bundle `IsLayeredChart Φ H ρ M η` (T1) reviewed by
RV89), `D = linearizingMap (Φ - Φ′(0)) H`, through
P5a for every chart (`exists_norm_sub_towerFlatVariationalH_linearizingMap_le_of_isLayeredChart`):
with `K = 24 M / ρ²`, `a = min (ρ / 8) (1 / (4 K η + 1))` and `B = B_H · 2 K`, the constant is
`C = (64/3) (d − 1) ((1 + B a) L)³ e^{4 (1 + B a) a L}`, explicit in `d`, `L` and `(ρ, M, η)`;
`B_H` and `ϱ₀` are chosen before the algebra and the chart.

* `exists_norm_deriv_quarticRemainder_halfSum_le_of_isLayeredChart` (P5b for every chart, a
  REDUCTION to T1, premise `IsLayeredChart`);
* `exists_norm_deriv_quarticRemainder_halfSum_towerFlat_le_via_isLayeredChart`: the present
  statement of P5b re-derived as the instance at the (0.4) chart;
* `exists_norm_deriv_quarticRemainder_halfSum_towerFlat_le_via_isLayeredChart_separated`: its
  witness on the domain sequence with a non-vacuous separation.
-/

@[expose] public section

open NormedSpace

universe uA

namespace LatticeGauge

section Uniform

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **CMP 102b P5b for every chart of the retained rows** ((90), first line; D.md:107–113; at the
flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed; uniformity in
`N`, `K`, `Ω` is not asserted here: the chart constants are bound after the tower). A REDUCTION to
T1: the premise is `IsLayeredChart Φ H ρ M η` (for the (0.4) chart it is
`isLayeredChart_structureNewCoordC`). There are `B_H ≥ 0` and `ϱ₀`, depending on `d` and `L ≥ 2`
only (chosen before the algebra and the chart), such that for every finite-dimensional C⋆-algebra,
every domain sequence with `ϱ ≥ ϱ₀`, every complete axial order, every `Φ` with the fields (1)–(2)
of the bundle `IsLayeredChart Φ H ρ M η` reviewed by RV89, with `K = 24 M / ρ²`,
`a = min (ρ / 8) (1 / (4 K η + 1))`, `B = B_H · 2 K`, every `A′` with `‖A′‖ < a` and
`Z = A′ − H D(A′)` (`D = linearizingMap (Φ - Φ′(0)) H`), every unitary background `W`, functional
`τ`, plaquette set `P`, link `b` and value `z`: the derivative at `Z` in the direction `z δ_b` of
the degree `≥ 4` half-sum is at most `‖τ‖ C ‖A′‖³ ℓ(b)^{-3} ‖z‖`,
`C = (64/3) (d − 1) ((1 + B a) L)³ e^{4 (1 + B a) a L}`. -/
theorem exists_norm_deriv_quarticRemainder_halfSum_le_of_isLayeredChart [Nonempty ι]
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
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
        Z = ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
          (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o)
            A')) →
        ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (τ : A →L[ℂ] ℂ)
          (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
          (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (z : A),
          ‖deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
            (τ (((((covPathGens (fun μ ↦ Pi.single μ 1) W
                (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
              List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                p.site (squareWord p)).map (Complex.I • ·))) *
              ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary A) : A)) +
            τ ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ : unitary A) : A) *
              ((((covPathGens (fun μ ↦ Pi.single μ 1) W
                (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                p.site (squareWord p)).reverse.map ((-Complex.I) • ·)).map exp).prod -
              List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))))) 0‖ ≤
            ‖τ‖ * ((64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + B * a) * L) ^ 3 *
              Real.exp (4 * ((1 + B * a) * a * L))) * ‖A'‖ ^ 3 *
              (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ * ‖z‖ := by
  obtain ⟨BH, hBH, ϱ₀, H⟩ :=
    exists_norm_sub_towerFlatVariationalH_linearizingMap_le_of_isLayeredChart (ι := ι) (L := L) hL
  refine ⟨BH, hBH, max ϱ₀ 2, fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' Φ ρ M η hch a B ha' hB'
    A' hA' Z hZ W τ P b z ↦ ?_⟩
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
  have hY0 : 0 ≤ (1 + B * a) * (L : ℝ) :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hB ha.le)) (Nat.cast_nonneg _)
  have hϱ0 : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ1 : 1 < ϱ := by
    have := (le_max_right ϱ₀ 2).trans hϱ
    linarith
  have hr0 : 0 ≤ ‖A'‖ := norm_nonneg _
  have hℓb : 1 ≤ Multiscale.layerScale L K Ω b.site :=
    Multiscale.one_le_layerScale (by have := NeZero.pos L; omega) _
  have hℓb0 : 0 < Multiscale.layerScale L K Ω b.site := by linarith
  have hc0 : 0 ≤ (1 + B * ‖A'‖) * ‖A'‖ :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hB hr0)) hr0
  -- the stencil of `b`: `‖Z(l)‖ ≤ (1 + B ‖A′‖) ‖A′‖ L ℓ(b)⁻¹`
  have hstencil : ∀ p ∈ P, b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p) →
      ∀ l ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
        ‖Z l‖ ≤ (1 + B * ‖A'‖) * ‖A'‖ * L * (Multiscale.layerScale L K Ω b.site)⁻¹ := by
    intro p _ hb l hl
    have h1 := (H ϱ hϱ0 A N K Mc Ω hΩ o ho ho' Φ ρ M η hch A' hA'a l.site l.dir l.dir).1
    rw [← hB', ← hZ] at h1
    have h2 : Multiscale.layerScale L K Ω b.site ≤ L * Multiscale.layerScale L K Ω l.site :=
      (hΩ.toTruncatedResponseTower hϱ1).srcScale_le_mul_of_mem_pathLinks_squareWord hL p hl hb
    have hℓl : 0 < Multiscale.layerScale L K Ω l.site := by
      have : 1 ≤ Multiscale.layerScale L K Ω l.site :=
        Multiscale.one_le_layerScale (by have := NeZero.pos L; omega) _
      linarith
    have h3 : (Multiscale.layerScale L K Ω l.site)⁻¹ ≤
        L * (Multiscale.layerScale L K Ω b.site)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hℓb0]
      calc (Multiscale.layerScale L K Ω l.site)⁻¹ * Multiscale.layerScale L K Ω b.site
          ≤ (Multiscale.layerScale L K Ω l.site)⁻¹ * (L * Multiscale.layerScale L K Ω l.site) :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hℓl.le)
        _ = L := by
            rw [mul_comm (L : ℝ), ← mul_assoc, inv_mul_cancel₀ hℓl.ne', one_mul]
    calc ‖Z l‖ ≤ (1 + B * ‖A'‖) * ‖A'‖ * (Multiscale.layerScale L K Ω l.site)⁻¹ := h1
      _ ≤ (1 + B * ‖A'‖) * ‖A'‖ * (L * (Multiscale.layerScale L K Ω b.site)⁻¹) :=
          mul_le_mul_of_nonneg_left h3 hc0
      _ = _ := by ring
  obtain ⟨u, hu⟩ : ∃ u : ℝ,
      u = (1 + B * ‖A'‖) * ‖A'‖ * L * (Multiscale.layerScale L K Ω b.site)⁻¹ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact mul_nonneg (mul_nonneg hc0 (Nat.cast_nonneg _)) (inv_nonneg.2 hℓb0.le)
  have hst := norm_deriv_quarticRemainder_halfSum_single_le_of_stencil
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W τ P Z b hu0
    (fun p hp hb l hl ↦ (hstencil p hp hb l hl).trans_eq hu.symm) z
  have hX0 : 0 ≤ (1 + B * ‖A'‖) * (L : ℝ) :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hB hr0)) (Nat.cast_nonneg _)
  have hX : (1 + B * ‖A'‖) * (L : ℝ) ≤ (1 + B * a) * L :=
    mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hA'.le hB])
      (Nat.cast_nonneg _)
  have huU : u ≤ (1 + B * a) * a * L := by
    have hinv : (Multiscale.layerScale L K Ω b.site)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓb
    have h := mul_le_mul (mul_le_mul hX hA'.le hr0 hY0) hinv (inv_nonneg.2 hℓb0.le)
      (mul_nonneg hY0 ha.le)
    rw [hu]
    linarith [h]
  have hu3 : u ^ 3 = ((1 + B * ‖A'‖) * L) ^ 3 *
      (‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹) := by
    rw [hu]
    ring
  have hR : 0 ≤ ‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ := by positivity
  have hA0 : 0 ≤ ‖τ‖ * (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) := by positivity
  have he : Real.exp (4 * u) ≤ Real.exp (4 * ((1 + B * a) * a * L)) :=
    Real.exp_le_exp.2 (by linarith)
  calc _ ≤ ‖τ‖ * (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * u ^ 3 * Real.exp (4 * u) * ‖z‖ :=
        hst
    _ = (‖τ‖ * (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ)) *
          ((((1 + B * ‖A'‖) * L) ^ 3 *
            (‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹)) * Real.exp (4 * u)) * ‖z‖ := by
        rw [hu3]
        ring
    _ ≤ (‖τ‖ * (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ)) *
          ((((1 + B * a) * L) ^ 3 * (‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹)) *
            Real.exp (4 * ((1 + B * a) * a * L))) * ‖z‖ := by
        have hm := mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hX0 hX 3) hR) he
          (Real.exp_pos _).le (mul_nonneg (pow_nonneg hY0 3) hR)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hA0) (norm_nonneg _)
    _ = _ := by ring

end Uniform

section Instance

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **CMP 102b P5b at the (0.4) chart, as an instance of P5b for every chart** (at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed). WEAKER THAN THE
PRINT IN THE CONSTANTS, as the present statement: `a`, `C`, `ϱ₀` depend on `d`, `L` and the
algebra `A`, the last ONLY through the constants `(ρ, M, η)` of T1 at `A`
(`isLayeredChart_structureNewCoordC`, existential after `A`). The statement of
`exists_norm_deriv_quarticRemainder_halfSum_towerFlat_le`, re-derived from
`exists_norm_deriv_quarticRemainder_halfSum_le_of_isLayeredChart`. -/
theorem exists_norm_deriv_quarticRemainder_halfSum_towerFlat_le_via_isLayeredChart [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
          Z = ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
            (towerFlatLinearizingMap A L K N Ω o A')) →
        ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (τ : A →L[ℂ] ℂ)
          (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
          (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (z : A),
          ‖deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
            (τ (((((covPathGens (fun μ ↦ Pi.single μ 1) W
                (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
              List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                p.site (squareWord p)).map (Complex.I • ·))) *
              ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary A) : A)) +
            τ ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ : unitary A) : A) *
              ((((covPathGens (fun μ ↦ Pi.single μ 1) W
                (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                p.site (squareWord p)).reverse.map ((-Complex.I) • ·)).map exp).prod -
              List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))))) 0‖ ≤
            ‖τ‖ * C * ‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ * ‖z‖ := by
  obtain ⟨BH, hBH, ϱ₀, H⟩ :=
    exists_norm_deriv_quarticRemainder_halfSum_le_of_isLayeredChart (ι := ι) (L := L) hL
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱc, Hc⟩ := isLayeredChart_structureNewCoordC (ι := ι) A L hL
  have ha : 0 < min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) :=
    lt_min (by linarith) (by positivity)
  have hB : 0 ≤ BH * (2 * (24 * M / ρ ^ 2)) := by positivity
  have hY0 : 0 ≤ (1 + BH * (2 * (24 * M / ρ ^ 2)) *
      min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))) * (L : ℝ) :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hB ha.le)) (Nat.cast_nonneg _)
  refine ⟨min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)), ha,
    (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + BH * (2 * (24 * M / ρ ^ 2)) *
      min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))) * L) ^ 3 *
      Real.exp (4 * ((1 + BH * (2 * (24 * M / ρ ^ 2)) *
        min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))) *
        min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) * L)),
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hY0 3)) (Real.exp_pos _).le,
    max ϱ₀ ϱc, fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' Z hZ W τ P b z ↦ ?_⟩
  have hch := (Hc ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho').1
  refine (H ϱ ((le_max_left _ _).trans hϱ) A N K Mc Ω hΩ o ho ho' _ ρ M η hch _ _ rfl rfl
    A' hA' Z hZ W τ P b z).trans (le_of_eq ?_)
  ring

/-- **CMP 102b P5b at the (0.4) chart on a domain sequence with a non-vacuous separation** (the
witness of `exists_norm_deriv_quarticRemainder_halfSum_towerFlat_le_via_isLayeredChart`; at the
flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed): with its
`a`, `C`, `ϱ₀`, for EVERY `ϱ ≥ ϱ₀` the bound holds on the domain sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside `Ω₀` and a site of
`Ω₁`, a site of `Ω₀ ∖ Ω₁`, retained rows of both levels, the guard, a complete axial order). -/
theorem exists_norm_deriv_quarticRemainder_halfSum_towerFlat_le_via_isLayeredChart_separated
    [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A,
          Z = ScaledSup.toFun (A' - towerFlatVariationalH A L 1 N Ω o
            (towerFlatLinearizingMap A L 1 N Ω o A')) →
        ∀ (W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) (τ : A →L[ℂ] ℂ)
          (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N 1)) ι))
          (b : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (z : A),
          ‖deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
            (τ (((((covPathGens (fun μ ↦ Pi.single μ 1) W
                (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A))
                p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
              List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A))
                p.site (squareWord p)).map (Complex.I • ·))) *
              ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary A) : A)) +
            τ ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ : unitary A) : A) *
              ((((covPathGens (fun μ ↦ Pi.single μ 1) W
                (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A))
                p.site (squareWord p)).reverse.map ((-Complex.I) • ·)).map exp).prod -
              List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A))
                p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))))) 0‖ ≤
            ‖τ‖ * C * ‖A'‖ ^ 3 * (Multiscale.layerScale L 1 Ω b.site ^ 3)⁻¹ * ‖z‖ := by
  obtain ⟨a, ha, C, hC, ϱ₀, H⟩ :=
    exists_norm_deriv_quarticRemainder_halfSum_towerFlat_le_via_isLayeredChart
      (ι := ι) (A := A) hL
  refine ⟨a, ha, C, hC, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

end Instance

end LatticeGauge
