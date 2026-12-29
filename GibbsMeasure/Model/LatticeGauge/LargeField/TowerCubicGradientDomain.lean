/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerCubicGradient

/-!
# CMP 102b P5c on the first domain `Ω₀`: the boundary term

T. Bałaban, CMP 102 (1985) 277, (91) (D.md:121: the sum runs over the plaquettes of the first
domain) and (93) (D.md:129–133: "We transform the first term integrating by parts"; the print
writes no boundary term — whole-file grep of D: "boundary" 0 hits, "by parts" 1 hit, D:129). At
the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

* `exists_norm_deriv_flatCubic_halfSum_towerFlat_le_of_domain` (**P5c on `Ω₀`**): the bound of
  `exists_norm_deriv_flatCubic_halfSum_towerFlat_le` for the plaquette set `P_in(Ω₀)` of the
  split (all four corners in `Ω₀ = Ω 0`, the weight of
  `exists_hasFDerivAt_towerFlatAction_sub_trace`),
  with the constant `C = 8 (d - 1)(1 + B a)² (20 L³ + 2 L⁴) + 48 d (1 + B a)² L²`. FILLED: the
  boundary rows the print's integration by parts leaves out. At a link every plaquette of whose
  star is in `P` (an interior row) the boundary term `β` of the stencil bound vanishes
  (`symmPlaquette_indicator_eq_of_forall_mem`); otherwise the link lies in the outer layer
  `j(b) = 0` (`IsDomainSequence.forall_mem_or_layer_eq_zero`, the separation `ϱ ≥ 2`), where
  `ℓ(b) = 1`, `β ≤ d`, and the term `6 a² β ≤ 6 d ((1 + B a) r L)²` is of the printed form
  `O(1) ε₃² (L^0 η)^{-3}`.
* `exists_norm_deriv_flatCubic_halfSum_towerFlat_le_of_domain_separated`: its instance on the
  domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated`, whose `Ω₀` is a proper
  subset of the torus (a site outside `Ω₀`), so that boundary rows occur.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **CMP 102b P5c on the first domain, with its boundary term** ((91)–(96), D.md:117–153; at the
flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed): the
statement of `exists_norm_deriv_flatCubic_halfSum_towerFlat_le` for the plaquette set `P` of the
first domain, `p ∈ P ↔` the four corners of `p` lie in `Ω₀ = Ω 0` (the weight of the split and of
`exists_hasFDerivAt_towerFlatAction_sub_trace`): on the ball (77) (layered norm `< a`, `‖A′‖ ≤ r`,
first differences of `A′` at most `r ℓ⁻²`, hypotheses of the source), at `Z = A′ − H D(A′)`,
`‖d/dt F_P(Z + t z δ_b)|₀‖ ≤ ‖τ‖ C r² ℓ(b)^{-3} ‖z‖` with
`C = 8 (d - 1)(1 + B a)² (20 L³ + 2 L⁴) + 48 d (1 + B a)² L²`, `a`, `B` of P5a — the print's
`O(1) ε₃² (L^j η)^{-3}`. FILLED (the boundary rows of the print's integration by parts in (93)):
an interior row has no boundary term; a boundary row lies in the outer layer, where `ℓ(b) = 1`. -/
theorem exists_norm_deriv_flatCubic_halfSum_towerFlat_le_of_domain [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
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
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_sub_towerFlatVariationalH_linearizingMap_le (ι := ι) (A := A) hL
  have hY0 : 0 ≤ 1 + B * a := by positivity
  refine ⟨a, ha,
    (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (1 + B * a) ^ 2 * (20 * (L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 4) +
    48 * (Fintype.card ι : ℝ) * (1 + B * a) ^ 2 * (L : ℝ) ^ 2),
    by positivity, max ϱ₀ 2,
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' r hr hgrad Z hZ P hP τ hτ hτs b z ↦ ?_⟩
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
    have h1 := (H ϱ hϱ0 N K Mc Ω hΩ hN o ho ho' A' hA' y β β).1
    rw [← hZ] at h1
    have hc : (1 + B * ‖A'‖) * ‖A'‖ ≤ (1 + B * a) * r := mul_le_mul hBA hr (norm_nonneg _) hY0
    calc ‖Z ⟨y, β⟩‖ ≤ (1 + B * ‖A'‖) * ‖A'‖ * (Multiscale.layerScale L K Ω y)⁻¹ := h1
      _ ≤ (1 + B * a) * r * (L * s) :=
          mul_le_mul hc (hsc y hy).2 (hsc y hy).1 (mul_nonneg hY0 hr0)
      _ = α := by rw [hα]; ring
  have hgr : ∀ y, Multiscale.layerScale L K Ω x ≤ L * Multiscale.layerScale L K Ω y →
      ∀ α' β, ‖Z ⟨y + Pi.single α' 1, β⟩ - Z ⟨y, β⟩‖ ≤ γ := by
    intro y hy α' β
    have h2 := (H ϱ hϱ0 N K Mc Ω hΩ hN o ho ho' A' hA' y β α').2
    rw [← hZ] at h2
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

/-- **CMP 102b P5c on the first domain, on a domain sequence with a non-vacuous separation and a
proper first domain** (the witness of `exists_norm_deriv_flatCubic_halfSum_towerFlat_le_of_domain`;
at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
with its `a`, `C`, `ϱ₀`, for EVERY `ϱ ≥ ϱ₀` the bound holds on the domain sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside `Ω₀` — so `P_in(Ω₀)`
is not every plaquette and boundary rows occur — a site of `Ω₁`, a site of `Ω₀ ∖ Ω₁`, retained rows
of both levels, the guard, a complete axial order). -/
theorem exists_norm_deriv_flatCubic_halfSum_towerFlat_le_of_domain_separated [Nonempty ι]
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
        ∀ P : Finset (LatticePlaquette (ι → ZMod (towerSize L N 1)) ι),
          (∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆
            (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))) →
        ∀ τ : A →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) → (∀ u, τ (star u) = star (τ u)) →
        ∀ (b : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (z : A),
          ‖deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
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
    exists_norm_deriv_flatCubic_halfSum_towerFlat_le_of_domain (ι := ι) (A := A) hL
  refine ⟨a, ha, C, hC, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

end LatticeGauge
