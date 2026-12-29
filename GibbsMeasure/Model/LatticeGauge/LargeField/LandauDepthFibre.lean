/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthQuadratic
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthStationarity
public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintC

/-!
# Criticality on the retained fibre in straightened coordinates

An interior bound on the physical link values suffices to test the equation at
a nonzero base point. The chart need only straighten the retained constraint on
the real colour space. The complex equation tests the full constraint kernel.
-/

@[expose] public section

open Finset Filter Topology Matrix Complex

namespace LatticeGauge.LargeField

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Type*) [CStarAlgebra A]
  [FiniteDimensional ℂ A] [Nontrivial A] {L : ℕ} [NeZero L]

/-- Every real kernel line of a straightened chart stays on the physical
fibre locally. The radius is uniform in the depth, volume and chart. -/
theorem exists_star_dotProduct_wilsonActionC_eq_zero_of_retained (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ a > 0,
    ∀ {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K Mc ϱ Ω →
    let X := ι → ZMod (towerSize L N K)
    let Y := FineField ι A L N K
    let Z := LatticeLink X ι → A
    ∀ W : LatticeLink X ι → unitary A,
    (∀ p : LatticePlaquette X ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε / layerScale L K Ω p.site ^ 2) →
    ∀ (𝔤 : Submodule ℝ A), 𝔤 ≤ selfAdjoint.submodule ℝ A →
    let C := {y : Y | ∀ l, (y l : A) ∈ 𝔤}
    let data := fun (y : Y) (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord contourFamily W i y b.1
    let Φ := structureNewCoordC contourFamily W (retainedBonds L N K Ω)
    ∀ y : Y, (∀ l, layerScale L K Ω l.site * ‖(y l : A)‖ < a) →
    (∀ i b, (data y i b : A) = Φ (fun l ↦ (y l : A)) i b) ∧
    ∀ (τ : A →L[ℂ] ℂ), (∀ u, τ (star u) = star (τ u)) →
    IsCriticalConfiguration id (fun w ↦ plaquetteAction (Pi.single · 1)
      (reCLM ∘L τ.restrictScalars ℝ) univ (twistField W w)) data C (data y) y →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (T : E →ₗ[ℂ] Z) (χ : E → Z) (x : E)
      (Q : E →ₗ[ℂ] (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → A),
    DifferentiableAt ℂ χ x → χ x = (fun l ↦ (y l : A)) → (∀ l, T x l ∈ 𝔤) →
    (∀ᶠ z in 𝓝 x, (∀ l, T z l ∈ 𝔤) → (∀ l, χ z l ∈ 𝔤) ∧ Φ (χ z) = Q z) →
    ∀ {I J B : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype B]
      (v : (I → ℂ) →ₗ[ℂ] E) (P : Matrix J I ℂ),
    (∀ d, P *ᵥ d = 0 → P *ᵥ star d = 0) →
    (∀ d, P *ᵥ d = 0 → star d = d → (∀ l, T (v d) l ∈ 𝔤) ∧ Q (v d) = 0) →
    ∀ (M : Matrix I I ℂ) (D : Matrix I B ℂ) (R : Matrix B B ℂ) (U : Matrix J J ℂ)
      (z : I → ℂ), R *ᵥ (Dᴴ *ᵥ z) = 0 →
    let F := fun w ↦ weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W (χ w)
    let f := fun i ↦ fderiv ℂ F x (v (Pi.single i 1)) - (M *ᵥ z) i
    ∀ d, P *ᵥ d = 0 → star d ⬝ᵥ ((M + D * R * Dᴴ + Pᴴ * U * P) *ᵥ z + f) = 0 := by
  obtain ⟨ν, ϱ₀, ε, hε, a, ha, C₀, -, H⟩ :=
    exists_towerNewCoordC_eq_coe_and_norm_sub_le_of_retained (ι := ι) A hL
  refine ⟨ν, ϱ₀, ε, hε, a, ha, ?_⟩
  intro N K Mc _ ϱ Ω hN hϱ hΩ X Y Z W hW 𝔤 h𝔤 C data Φ y hy
  have he (w : Y) (hw : ∀ l, layerScale L K Ω l.site * ‖(w l : A)‖ < a)
      (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) :
      Φ (fun l ↦ (w l : A)) i b = (data w i b : A) :=
    (H hN hϱ hΩ W w a ha.le le_rfl hW (fun l ↦ (hw l).le) i b).2.1
  refine ⟨fun i b ↦ (he y hy i b).symm, ?_⟩
  intro τ hτ hc E _ _ T χ x Q hχ hx hTx hs I J B _ _ _ _ v P hP hv M D R U z hz
  apply hc.star_dotProduct_wilsonActionC_eq_zero (Pi.single · 1) W τ hτ χ hχ hx v P hP
    _ M D R U z hz
  intro d hd hr
  obtain ⟨hd', hq⟩ := hv d hd hr
  let g := fun t : ℝ ↦ x + (t : ℂ) • v d
  have hg : Tendsto g (𝓝 0) (𝓝 x) := by
    have h : Continuous g := continuous_const.add (continuous_ofReal.smul continuous_const)
    simpa [g] using h.tendsto 0
  have hsmall (l : LatticeLink X ι) :
      ∀ᶠ w in 𝓝 x, layerScale L K Ω l.site * ‖χ w l‖ < a := by
    have hh : ContinuousAt (fun w ↦ layerScale L K Ω l.site * ‖χ w l‖) x :=
      continuousAt_const.mul ((continuous_apply l).continuousAt.comp hχ.continuousAt).norm
    exact hh.eventually (gt_mem_nhds (by simpa only [hx] using hy l))
  filter_upwards [hg.eventually hs, hg.eventually (eventually_all.mpr hsmall)] with t ht ht'
  have hg' (l) : T (g t) l ∈ 𝔤 := by
    unfold g
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, Complex.coe_smul]
    exact 𝔤.add_mem (hTx l) (𝔤.smul_mem t (hd' l))
  obtain ⟨hm, heq⟩ := ht hg'
  let w : Y := fun l ↦ ⟨χ (g t) l, h𝔤 (hm l)⟩
  refine ⟨w, hm, ?_, rfl⟩
  have hxy := (hs.self_of_nhds hTx).2
  rw [hx] at hxy
  have hw : Φ (fun l ↦ (w l : A)) = Φ (fun l ↦ (y l : A)) := by
    refine heq.trans (Eq.trans ?_ hxy.symm)
    simp only [g, map_add, map_smul, hq, smul_zero, add_zero]
  funext i b
  apply Subtype.ext
  exact (he w ht' i b).symm.trans ((congrFun (congrFun hw i) b).trans (he y hy i b))

end LatticeGauge.LargeField
