/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.HolomorphicQuarticGradient
public import GibbsMeasure.Model.LatticeGauge.TruncatedResponseHessian
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerFlatVariationalHGradient
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapSeparated

/-!
# CMP 102b P5b: the quartic remainder of the action at `Z = A′ − H D(A′)`, per link

T. Bałaban, CMP 102 (1985) 277, (90) (D.md:107–113, journal p. 291): the first line
`Σ_{p ∈ st(b)} ((∂/∂A(b)) V₀′)(A′ − H D(A′), ∂p)` of (90), whose derivative "satisfies a bound
similar to the bound (40) … but with the power of `|A|` lower by 1, and with a different absolute
constant"; at `U₀ = 1` the part `V₀′` of (39)–(40) is the part of degree `≥ 4` of the plaquette
terms (the `ε₁`-terms of (40) vanish). Here at COMPLEX fields, as Proposition 4 requires (`A′`
with values in the complexified algebra), at the flat background (U₀ = 1), the §F use of
CMP 102b; the regular-background form is owed.

* `exists_norm_deriv_quarticRemainder_halfSum_towerFlat_le` (**P5b**): there are `a > 0`, `C ≥ 0`
  and `ϱ₀` such that on the layered ball of radius `a` the derivative at
  `Z = A′ − H D(A′)` in the direction `z` at the link `b` of the degree `≥ 4` half-sum `V₄` of the
  plaquette terms (any plaquette set, any unitary background `W`; `W = 1` is the flat case) is at
  most `‖τ‖ C ‖A′‖³ ℓ(b)^{-3} ‖z‖` — the print's `O(1) ε₃³ (L^j η)^{-3}` for this piece (the
  `ε₃³` of `O(1) ε₃² (ε₁ + ε₃)`), with `ε₃ ↦ ‖A′‖`, `L^j η ↦ ℓ(b)`; its witness `…_separated` on
  the domain sequence with a non-vacuous separation.

Inputs: the stencil bound `norm_deriv_quarticRemainder_halfSum_single_le_of_stencil`
(`‖τ‖ (64/3) (d − 1) u³ e^{4u} ‖z‖`); P5a
(`exists_norm_sub_towerFlatVariationalH_linearizingMap_le`, `‖Z(l)‖ ≤ (1 + B ‖A′‖) ‖A′‖ ℓ(l)⁻¹`);
the scales of the links of one plaquette have ratio at most `L`
(`TruncatedResponseTower.srcScale_le_mul_of_mem_pathLinks_squareWord`, the separation
`ϱ > 1`), so `u = (1 + B ‖A′‖) ‖A′‖ L ℓ(b)⁻¹` on the stencil of `b`. Constant:
`C = (64/3) (d − 1) ((1 + B a) L)³ e^{4 (1 + B a) a L}`.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **CMP 102b P5b: the derivative of the quartic remainder at `Z = A′ − H D(A′)`, per link**
((90), first line; D.md:107–113; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed): there are `a > 0`, `C ≥ 0` and `ϱ₀`, depending on `d`, `L ≥ 2`
and `A` only, such that for every tower with `2 (R + 1) ≤ L N`, every depth, every domain sequence
with `ϱ ≥ ϱ₀`, every complete axial order, every `A′` of the layered ball of radius `a` and
`Z = A′ − H D(A′)` (`D` the linearising map of (0.4), `H` the flat `H`), every unitary background
`W` (the flat background is `W = 1`), functional `τ`, plaquette set `P`, link `b` and value
`z ∈ A`: the derivative at `Z` in the direction `z δ_b` of
`V₄ = Σ_{p ∈ P} ½ (τ (R₄(y_p) W_p) + τ (W_p⁻¹ R₄(y′_p)))` is at most
`‖τ‖ C ‖A′‖³ ℓ(b)^{-3} ‖z‖`, the print's `O(1) ε₃³ (L^j η)^{-3}` for the quartic piece of (90)
with `ε₃ ↦ ‖A′‖`, `L^j η ↦ ℓ(b)`; `C = (64/3) (d − 1) ((1 + B a) L)³ e^{4 (1 + B a) a L}`, `B` of
P5a. At complex fields (`A′` with values in the complexified algebra, as in Proposition 4). -/
theorem exists_norm_deriv_quarticRemainder_halfSum_towerFlat_le [Nonempty ι]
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
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_sub_towerFlatVariationalH_linearizingMap_le (ι := ι) (A := A) hL
  have hY0 : 0 ≤ (1 + B * a) * (L : ℝ) :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hB ha.le)) (Nat.cast_nonneg _)
  refine ⟨a, ha, (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + B * a) * L) ^ 3 *
      Real.exp (4 * ((1 + B * a) * a * L)),
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hY0 3)) (Real.exp_pos _).le, max ϱ₀ 2,
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' Z hZ W τ P b z ↦ ?_⟩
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
    have h1 := (H ϱ hϱ0 N K Mc Ω hΩ hN o ho ho' A' hA' l.site l.dir l.dir).1
    rw [← hZ] at h1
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

/-- **CMP 102b P5b on a domain sequence with a non-vacuous separation** (the witness of
`exists_norm_deriv_quarticRemainder_halfSum_towerFlat_le`; at the flat background (U₀ = 1), the
§F use of CMP 102b; the regular-background form is owed): with its `a`, `C`, `ϱ₀`, for EVERY
`ϱ ≥ ϱ₀` the bound holds on the domain sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside `Ω₀` and a site of
`Ω₁`, a site of `Ω₀ ∖ Ω₁`, retained rows of both levels, the guard, a complete axial order). -/
theorem exists_norm_deriv_quarticRemainder_halfSum_towerFlat_le_separated [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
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
    exists_norm_deriv_quarticRemainder_halfSum_towerFlat_le (ι := ι) (A := A) hL
  refine ⟨a, ha, C, hC, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

end LatticeGauge
