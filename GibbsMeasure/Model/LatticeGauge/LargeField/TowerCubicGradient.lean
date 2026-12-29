/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.HolomorphicCubicGradient
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerQuarticGradient

/-!
# CMP 102b P5c: the cubic part of the action at `Z = A′ − H D(A′)`, per link

T. Bałaban, CMP 102 (1985) 277, (91)–(96) (D.md:117–153, journal p. 292): the terms of `V`
"connected with the first expression on the right-hand side of the equality (39)", whose
functional derivatives the print estimates by `O(1) |DA′| |A′|` and `O(1) |∇A′| |A′|`, hence by
`O(1) ε₃² (L^j η)^-3` on the ball (77). Here at COMPLEX fields, as Proposition 4 requires, at
the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

* `exists_norm_deriv_flatCubic_halfSum_towerFlat_le` (**P5c, plaquette set = the whole torus**):
  FIRST, what it does not cover: the plaquette set is that of the whole torus (the weight `c ≡ 1`
  of the split); for a proper first domain `Ω₀` the boundary term `β` of the stencil bound is
  not treated here. There are `a > 0`, `C ≥ 0` and `ϱ₀` such that on the ball (77) — the layered
  norm `‖A′‖ < a`, `‖A′‖ ≤ r` and the first differences of `A′` at most `r ℓ⁻²` (the hypothesis
  of the source, `TowerGradientBall`) — the derivative at `Z = A′ − H D(A′)` in the direction
  `z δ_b` of the holomorphic flat cubic `F(V) = ∑_p ½ (τ ((T₄ - T₃)(y_p)) + τ ((T₄ - T₃)(y′_p)))`
  is at most `‖τ‖ C r² ℓ(b)^-3 ‖z‖` — the print's `O(1) ε₃² (L^j η)^-3` with `ε₃ ↦ r`,
  `L^j η ↦ ℓ(b)`. Constant: `C = 8 (d - 1) (1 + B a)² (20 L³ + 2 L⁴)`, `a`, `B` of P5a.
  ALTERNATIVE PROOF: one stencil bound for the whole cubic force
  (`norm_deriv_sum_halfSum_flatCubicTerm_single_le_of_stencil`, polarisation of the Hermitian
  bound) in place of the print's term-by-term (91)–(96); the stencil constants are
  `a_b = (1 + B a) r L ℓ(b)⁻¹` (P5a, first clause) and `g_b = (1 + B a) r L² ℓ(b)⁻²` (P5a,
  second clause, with the gradient hypothesis); the scales of the sites within torus distance
  two of `b` have ratio at most `L` (`TruncatedResponseTower.layer_le_add_one_of_torusDist_le_two`).
* `exists_norm_deriv_flatCubic_halfSum_towerFlat_le_separated`: its instance on the domain
  sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` (a non-vacuous separation).
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **CMP 102b P5c: the derivative of the cubic part of the action at `Z = A′ − H D(A′)`, per
link, for the plaquette set of the whole torus** ((91)–(96), D.md:117–153; at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed). FIRST, what it
does not cover: the plaquette set is that of the whole torus (the weight `c ≡ 1` of the split);
for a proper first domain the boundary term of the stencil bound is not treated by this
statement. There are `a > 0`, `C ≥ 0` and `ϱ₀`, depending on `d`, `L ≥ 2` and `A` only, such that
for every tower with `2 (R + 1) ≤ L N`, every depth, every domain sequence with `ϱ ≥ ϱ₀`, every
complete axial order, every `A′` with `‖A′‖ < a`, `‖A′‖ ≤ r` and first differences
`‖A′(x + e_μ, ν) − A′(x, ν)‖ ≤ r ℓ(x)⁻²` (the ball (77), a hypothesis of the source),
`Z = A′ − H D(A′)`, every trace `τ` with `τ (u⋆) = (τ u)⋆`, link `b` and `z ∈ A`: the derivative
along the real line `t ↦ Z + t z δ_b` of the holomorphic flat cubic
`∑_p ½ (τ ((T₄ - T₃)(y_p)) + τ ((T₄ - T₃)(y′_p)))` at `W = 1` is at most
`‖τ‖ C r² ℓ(b)^{-3} ‖z‖`, the print's `O(1) ε₃² (L^j η)^{-3}` with `ε₃ ↦ r`, `L^j η ↦ ℓ(b)`;
`C = 8 (d - 1) (1 + B a)² (20 L³ + 2 L⁴)` with `a`, `B` of P5a. ALTERNATIVE PROOF (the stencil
bound of the whole cubic force by polarisation, not the print's term-by-term (91)–(96)). -/
theorem exists_norm_deriv_flatCubic_halfSum_towerFlat_le [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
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
        ∀ τ : A →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) → (∀ u, τ (star u) = star (τ u)) →
        ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (z : A),
          ‖deriv (fun t : ℝ ↦ ∑ p ∈ Finset.univ, (2 : ℂ)⁻¹ *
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
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_sub_towerFlatVariationalH_linearizingMap_le (ι := ι) (A := A) hL
  have hY0 : 0 ≤ 1 + B * a := by positivity
  refine ⟨a, ha, 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (1 + B * a) ^ 2 *
    (20 * (L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 4), by positivity, max ϱ₀ 2,
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' r hr hgrad Z hZ τ hτ hτs b z ↦ ?_⟩
  obtain ⟨x, μ⟩ := b
  have hϱ0 : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ1 : 1 < ϱ := by
    have := (le_max_right ϱ₀ 2).trans hϱ
    linarith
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
  -- the scales of the stencil: ratio at most `L`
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
  -- the stencil constants
  have hlink : ∀ y, Multiscale.layerScale L K Ω x ≤ L * Multiscale.layerScale L K Ω y →
      ∀ β, ‖Z ⟨y, β⟩‖ ≤ (1 + B * a) * r * L * s := by
    intro y hy β
    have h1 := (H ϱ hϱ0 N K Mc Ω hΩ hN o ho ho' A' hA' y β β).1
    rw [← hZ] at h1
    have hc : (1 + B * ‖A'‖) * ‖A'‖ ≤ (1 + B * a) * r := mul_le_mul hBA hr (norm_nonneg _) hY0
    calc ‖Z ⟨y, β⟩‖ ≤ (1 + B * ‖A'‖) * ‖A'‖ * (Multiscale.layerScale L K Ω y)⁻¹ := h1
      _ ≤ (1 + B * a) * r * (L * s) :=
          mul_le_mul hc (hsc y hy).2 (hsc y hy).1 (mul_nonneg hY0 hr0)
      _ = (1 + B * a) * r * L * s := by ring
  have hgr : ∀ y, Multiscale.layerScale L K Ω x ≤ L * Multiscale.layerScale L K Ω y →
      ∀ α β,
      ‖Z ⟨y + Pi.single α 1, β⟩ - Z ⟨y, β⟩‖ ≤ (1 + B * a) * r * L ^ 2 * s ^ 2 := by
    intro y hy α β
    have h2 := (H ϱ hϱ0 N K Mc Ω hΩ hN o ho ho' A' hA' y β α).2
    rw [← hZ] at h2
    have hℓ2 : 0 ≤ (Multiscale.layerScale L K Ω y ^ 2)⁻¹ := by
      rw [← inv_pow]
      exact pow_nonneg (hsc y hy).1 2
    calc ‖Z ⟨y + Pi.single α 1, β⟩ - Z ⟨y, β⟩‖
        ≤ ‖ScaledSup.toFun A' ⟨y + Pi.single α 1, β⟩ - ScaledSup.toFun A' ⟨y, β⟩‖ +
          B * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω y ^ 2)⁻¹ := h2
      _ ≤ r * (Multiscale.layerScale L K Ω y ^ 2)⁻¹ +
          B * (a * r) * (Multiscale.layerScale L K Ω y ^ 2)⁻¹ :=
          add_le_add (hgrad y α β)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 hB) hℓ2)
      _ = (1 + B * a) * r * ((Multiscale.layerScale L K Ω y)⁻¹) ^ 2 := by
          rw [inv_pow]
          ring
      _ ≤ (1 + B * a) * r * (L * s) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hsc y hy).1 (hsc y hy).2 2)
            (mul_nonneg hY0 hr0)
      _ = (1 + B * a) * r * L ^ 2 * s ^ 2 := by ring
  have hx0 : Multiscale.layerScale L K Ω x ≤ L * Multiscale.layerScale L K Ω x :=
    le_mul_of_one_le_left (by linarith) (by exact_mod_cast hL1)
  have hst := norm_deriv_sum_halfSum_flatCubicTerm_single_le_of_stencil
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
    (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) τ hτ hτs Finset.univ Z x μ
    (a := (1 + B * a) * r * L * s) (g := (1 + B * a) * r * L ^ 2 * s ^ 2) (δ := 0)
    (by positivity) (by positivity) le_rfl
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
  have hβ : ∀ ν : ι, symmPlaquette (fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      if p ∈ Finset.univ then (1 : ℝ) else 0) x μ ν -
      symmPlaquette (fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
        if p ∈ Finset.univ then (1 : ℝ) else 0) (x - Pi.single ν 1) μ ν = 0 := fun ν ↦ by
    simp [symmPlaquette]
  refine hst.trans ?_
  simp only [hβ, abs_zero, Finset.sum_const_zero, mul_zero, zero_mul, add_zero]
  have hs3 : (Multiscale.layerScale L K Ω x ^ 3)⁻¹ = s ^ 3 := by rw [hs, inv_pow]
  rw [hs3]
  have hq : 0 ≤ 16 * ‖τ‖ * ‖z‖ * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + B * a) * r) ^ 2 *
      (L : ℝ) ^ 4 * s ^ 3 * (1 - s) := by
    have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs1
    positivity
  calc _ = ‖τ‖ * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (1 + B * a) ^ 2 *
        (20 * (L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 4)) * r ^ 2 * s ^ 3 * ‖z‖ -
        16 * ‖τ‖ * ‖z‖ * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + B * a) * r) ^ 2 *
          (L : ℝ) ^ 4 * s ^ 3 * (1 - s) := by ring
    _ ≤ _ := sub_le_self _ hq

/-- **CMP 102b P5c on a domain sequence with a non-vacuous separation** (the witness of
`exists_norm_deriv_flatCubic_halfSum_towerFlat_le`; at the flat background (U₀ = 1), the §F use
of CMP 102b; the regular-background form is owed; plaquette set = the whole torus): with its `a`,
`C`, `ϱ₀`, for EVERY `ϱ ≥ ϱ₀` the bound holds on the domain sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside `Ω₀` and a site of
`Ω₁`, a site of `Ω₀ ∖ Ω₁`, retained rows of both levels, the guard, a complete axial order). -/
theorem exists_norm_deriv_flatCubic_halfSum_towerFlat_le_separated [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N 1)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L 1 Ω x ^ 2)⁻¹) →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A,
          Z = ScaledSup.toFun (A' - towerFlatVariationalH A L 1 N Ω o
            (towerFlatLinearizingMap A L 1 N Ω o A')) →
        ∀ τ : A →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) → (∀ u, τ (star u) = star (τ u)) →
        ∀ (b : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (z : A),
          ‖deriv (fun t : ℝ ↦ ∑ p ∈ Finset.univ, (2 : ℂ)⁻¹ *
              (τ (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A))
                  p.site (squareWord p)).map (Complex.I • ·)) -
                List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A))
                  p.site (squareWord p)).map (Complex.I • ·))) +
              τ (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A))
                  p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) -
                List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1)
                  (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A)
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A))
                  p.site (squareWord p)).reverse.map ((-Complex.I) • ·))))) 0‖ ≤
            ‖τ‖ * C * r ^ 2 * (Multiscale.layerScale L 1 Ω b.site ^ 3)⁻¹ * ‖z‖ := by
  obtain ⟨a, ha, C, hC, ϱ₀, H⟩ :=
    exists_norm_deriv_flatCubic_halfSum_towerFlat_le (ι := ι) (A := A) hL
  refine ⟨a, ha, C, hC, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

end LatticeGauge
