/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeSynthesis
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthProjection
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauPerturbedFrame

/-!
# Transport of the projected colour equation on a tower

The intertwiner acts on each holonomy before the contour average. Uniform
invertibility on both colour spaces then gives the projected equation in
the target representation, with the original background and domains.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι A κ κ' : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {L N K : ℕ} [NeZero L]

local notation "E" => EuclideanSpace ℂ κ
local notation "E'" => EuclideanSpace ℂ κ'

omit [DecidableEq κ] [DecidableEq κ'] [NeZero L] in
/-- The adjoint contour frame respects any intertwiner of the holonomies. -/
theorem map_star_contourFrame_of_intertwines
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (σ : unitary A → unitary (E →L[ℂ] E)) (ρ : unitary A → unitary (E' →L[ℂ] E'))
    (R : E →ₗ[ℂ] E')
    (hR : ∀ u v, R ((σ u : E →L[ℂ] E) v) = (ρ u : E' →L[ℂ] E') (R v))
    (m : ℕ) (x : ι → ZMod (towerSize L N K)) (v : E) :
    R (star (contourFrame _ L N K F W m x σ) v) =
      star (contourFrame _ L N K F W m x ρ) (R v) := by
  have hs (u) (z : E) :
      R (star (σ u : E →L[ℂ] E) z) = star (ρ u : E' →L[ℂ] E') (R z) := by
    have hh := hR u (star (σ u : E →L[ℂ] E) z)
    rw [← mul_apply_eq_comp, Unitary.mul_star_self_of_mem (σ u).2, one_apply_eq_self] at hh
    conv_rhs => rw [hh, ← mul_apply_eq_comp, Unitary.star_mul_self_of_mem (ρ u).2,
      one_apply_eq_self]
  have hr (c : ℝ) (z : E) : R (c • z) = c • R z := (R.restrictScalars ℝ).map_smul c z
  induction m generalizing v with
  | zero => simp [one_apply_eq_self]
  | succ m ih =>
    rw [contourFrame_succ, contourFrame_succ, star_mul, star_mul, mul_apply_eq_comp,
      mul_apply_eq_comp, ih]
    simp only [contourStep, star_smul, _root_.smul_apply, hr]
    congr 2
    simp only [ContinuousLinearMap.star_eq_adjoint, map_sum, _root_.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ hs _ _

variable [Nonempty ι] {a : ℝ}

/-- A common small curvature threshold for the two inverses used by the projection. -/
theorem exists_isUnit_landau_of_regular
    (σ : unitary A →* unitary (E →L[ℂ] E)) {C : ℝ} (hC : 0 ≤ C)
    (hσ : ∀ u, ‖(σ u : E →L[ℂ] E) - 1‖ ≤ C * ‖(u : A) - 1‖)
    (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω →
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
    (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
        ε / layerScale L K Ω pl.site ^ 2) →
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    IsUnit (multiscaleOperatorOn univ L K Ω (fun l ↦ σ (W l)) Q a) ∧
      IsUnit (cornerGreenSq univ L K Ω (fun l ↦ σ (W l)) Q a) := by
  obtain ⟨_, _, _, ϱ₀, ε, ν, -, -, -, hε, H⟩ :=
    exists_norm_multiscaleLandauOperators_contourFrame_le (ι := ι) σ hC hσ hL ha
  refine ⟨ν, ϱ₀, ε, hε, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg F hF W hw
  obtain ⟨-, hB, hK, -⟩ := H N K K Ω hg.isMultiscaleGeometry le_rfl hN
    (fun i _ hi x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱ (by positivity))
      (hg.separated i hi x hx y hy)) (univ : Finset ι).toList (nodup_toList _)
    (fun i ↦ mem_toList.mpr (mem_univ i)) F hF W ε hε.le le_rfl hw
  exact ⟨hB, hK⟩

/-- Change from the dual coordinates on an invariant real colour space to any
complex linear analysis map intertwining conjugation. No surjectivity is needed. -/
theorem exists_multiscaleLandauProjection_mulVec_eq_zero_of_colour
    {𝔤 : Submodule ℝ A} (b : Module.Basis κ ℝ 𝔤) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (E →L[ℂ] E)) {C : ℝ} (hC : 0 ≤ C)
    (hσ : ∀ u, ‖(σ u : E →L[ℂ] E) - 1‖ ≤ C * ‖(u : A) - 1‖)
    (hg : ∀ u, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A u))
    (hU : ∀ u i j, (σ u : E →L[ℂ] E) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : A)))
    (ρ : unitary A →* unitary (E' →L[ℂ] E')) {C' : ℝ} (hC' : 0 ≤ C')
    (hρ : ∀ u, ‖(ρ u : E' →L[ℂ] E') - 1‖ ≤ C' * ‖(u : A) - 1‖)
    (q : A →ₗ[ℂ] E') (hq : ∀ u y, q (unitaryConj u y) = (ρ u : E' →L[ℂ] E') (q y))
    (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω →
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
    (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
        ε / layerScale L K Ω pl.site ^ 2) →
    ∀ f : (ι → ZMod (towerSize L N K)) → A, (∀ x, f x ∈ 𝔤) →
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    let Q' := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z ρ)
    multiscaleLandauProjection univ L K Ω (fun l ↦ σ (W l)) Q a *ᵥ
      (fun z ↦ p z.1.2 (f z.1.1)) = 0 →
    multiscaleLandauProjection univ L K Ω (fun l ↦ ρ (W l)) Q' a *ᵥ
      (fun z ↦ q (f z.1.1) z.1.2) = 0 := by
  obtain ⟨ν, r, ε, hε, H⟩ := exists_isUnit_landau_of_regular (ι := ι) σ hC hσ hL ha
  obtain ⟨ν', r', ε', hε', H'⟩ := exists_isUnit_landau_of_regular (ι := ι) ρ hC' hρ hL ha
  refine ⟨max ν ν', max r r', min ε ε', lt_min hε hε', ?_⟩
  intro N K M _ ϱ Ω hN hr hΩ F hF W hw f hf Q Q'
  obtain ⟨hB, hK⟩ := H (le_of_max_le_left hN) (le_of_max_le_left hr) hΩ F hF W
    (fun l ↦ (hw l).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
  obtain ⟨hB', hK'⟩ := H' (le_of_max_le_right hN) (le_of_max_le_right hr) hΩ F hF W
    (fun l ↦ (hw l).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
  let S : E →ₗ[ℂ] A :=
    { toFun := fun v ↦ ∑ i, v i • (b i : A)
      map_add' := by intros; simp only [PiLp.add_apply, add_smul, sum_add_distrib]
      map_smul' := by
        intros
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply] }
  have hR (u) (v : E) : (q.comp S) ((σ u : E →L[ℂ] E) v) =
      (ρ u : E' →L[ℂ] E') (q.comp S v) :=
    (congrArg q (sum_smul_unitaryConj_of_apply_single b u (hg u) p hp _ (hU u) v)).trans
      (hq u (S v))
  refine multiscaleLandauProjection_mulVec_eq_zero_of_intertwines hΩ.isMultiscaleGeometry
    (fun l ↦ σ (W l)) (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    (fun l ↦ ρ (W l)) (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z ρ)
    (q.comp S) (fun l ↦ hR (W l))
    (fun x ↦ map_star_contourFrame_of_intertwines F W σ ρ (q.comp S) hR _ x)
    (fun z ↦ p z.2 (f z.1)) (fun z ↦ q (f z.1) z.2) (fun x ↦ ?_) hB hK hB' hK'
  change q (∑ i, p i (f x) • (b i : A)) = q (f x)
  let y : 𝔤 := ⟨f x, hf x⟩
  have hy : ∑ i, ((b.repr y i : ℝ) : ℂ) • (b i : A) = f x := by
    simpa only [Complex.coe_smul, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
      using congrArg (fun t : 𝔤 ↦ (t : A)) (b.sum_repr y)
  refine congrArg q (Eq.trans (sum_congr rfl fun i _ ↦ ?_) hy)
  rw [← hy]
  simp [map_sum, hp]

end LatticeGauge.Multiscale
