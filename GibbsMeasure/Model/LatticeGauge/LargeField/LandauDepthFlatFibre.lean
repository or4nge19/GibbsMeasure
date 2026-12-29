/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthFibre
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerFlatVariationalHGradient
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMap

/-!
# The retained equation in the flat variational chart

The layered curl ball controls every physical logarithm of the straightened
field. Its retained data are exactly the derivative at the origin applied to
the input. The variational map preserves the Landau rows on the same ball.
-/

@[expose] public section

open Finset Filter Topology Matrix Complex ScaledSup Metric

namespace LatticeGauge.LargeField

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] (A : Type*) [CStarAlgebra A]
  [FiniteDimensional ℂ A] [Nontrivial A] {L : ℕ} [NeZero L]

/-- At the flat background only preservation of the chosen real form is
needed from the chart on real inputs. No line admissibility premise enters
the equation at an interior critical field. -/
theorem exists_star_dotProduct_wilsonActionC_eq_zero_of_towerFlatLinearizingMap (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ a > 0,
    ∀ {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K Mc ϱ Ω →
    ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
    let X := ι → ZMod (towerSize L N K)
    let Y := FineField ι A L N K
    let W := (1 : LatticeLink X ι → unitary A)
    let S := layerCurlScaling A L K N Ω
    let χ := fun x ↦ x - towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o x)
    let Q := fderiv ℂ (fun x : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (toFun x)) 0
    let data := fun (y : Y) (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord contourFamily W i y b.1
    ∀ x : ScaledSup S, ‖x‖ < a →
    (χ x = 0 ↔ x = 0) ∧ towerFlatLandau A L K N Ω o (χ x) = towerFlatLandau A L K N Ω o x ∧
    ∀ (𝔤 : Submodule ℝ A), 𝔤 ≤ selfAdjoint.submodule ℝ A →
    (∀ l, toFun x l ∈ 𝔤) →
    (∀ᶠ u in 𝓝 x, (∀ l, toFun u l ∈ 𝔤) → ∀ l, toFun (χ u) l ∈ 𝔤) →
    let C := {y : Y | ∀ l, (y l : A) ∈ 𝔤}
    ∃ y ∈ C, toFun (χ x) = (fun l ↦ (y l : A)) ∧
    (∀ i b, (data y i b : A) = Q x i b) ∧
    ∀ (τ : A →L[ℂ] ℂ), (∀ u, τ (star u) = star (τ u)) →
    IsCriticalConfiguration id (fun w ↦ plaquetteAction (Pi.single · 1)
      (reCLM ∘L τ.restrictScalars ℝ) univ (twistField W w)) data C (data y) y →
    ∀ {I J B : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype B]
      (v : (I → ℂ) →ₗ[ℂ] ScaledSup S) (P : Matrix J I ℂ),
    (∀ d, P *ᵥ d = 0 → P *ᵥ star d = 0) →
    (∀ d, P *ᵥ d = 0 → star d = d → (∀ l, toFun (v d) l ∈ 𝔤) ∧ Q (v d) = 0) →
    ∀ (M : Matrix I I ℂ) (D : Matrix I B ℂ) (R : Matrix B B ℂ) (U : Matrix J J ℂ)
      (z : I → ℂ), R *ᵥ (Dᴴ *ᵥ z) = 0 →
    let F := fun w ↦ weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W (toFun (χ w))
    let f := fun i ↦ fderiv ℂ F x (v (Pi.single i 1)) - (M *ᵥ z) i
    ∀ d, P *ᵥ d = 0 → star d ⬝ᵥ ((M + D * R * Dᴴ + Pᴴ * U * P) *ᵥ z + f) = 0 := by
  obtain ⟨ν₁, ϱ₁, ε₁, hε₁, r, hr, h₁⟩ :=
    exists_star_dotProduct_wilsonActionC_eq_zero_of_retained (ι := ι) A hL
  obtain ⟨a₃, ha₃, K₂, -, R₀, -, ϱ₃, -, h₃⟩ := towerFlatLinearizingMap_spec (ι := ι) A L hL
  obtain ⟨a₄, ha₄, B, hB, ϱ₄, h₄⟩ :=
    exists_norm_sub_towerFlatVariationalH_linearizingMap_le (ι := ι) (A := A) hL
  let a := min (min a₃ a₄) (min 1 (r / (1 + B)))
  refine ⟨max ν₁ (2 * (coarsePlaquetteRadius ι L + 1)),
    max ϱ₁ (max ϱ₃ ϱ₄), a, by unfold a; positivity, ?_⟩
  intro N K Mc _ ϱ Ω hN hϱ hΩ o ho ho' X Y W S χ Q data x hx
  have hn := (le_of_max_le_right hN).trans (Nat.le_mul_of_pos_left N (NeZero.pos L))
  have hpl (ε : ℝ) (hε : 0 < ε) (p : LatticePlaquette X ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε / layerScale L K Ω p.site ^ 2 := by
    simp only [W, plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
      OneMemClass.coe_one, sub_self, norm_zero]
    positivity
  obtain ⟨han, hspec, hland, hinv⟩ := h₃ ϱ (le_of_max_le_left (le_of_max_le_right hϱ))
    N K Mc Ω hΩ hn o ho ho'
  have hx₃ : x ∈ ball (0 : ScaledSup S) a₃ :=
    mem_ball_zero_iff.mpr (lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _)))
  have h0 : (0 : ScaledSup S) ∈ ball 0 a₃ := mem_ball_self ha₃
  have hχ₀ : χ 0 = 0 := by
    have hh := (hspec 0 h0).2.1
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, norm_le_zero_iff] at hh
    unfold χ
    rw [hh, map_zero, sub_zero]
  refine ⟨⟨fun he ↦ ?_, fun he ↦ (congrArg χ he).trans hχ₀⟩, hland x, ?_⟩
  · obtain ⟨w, -, -, hw⟩ := hinv (a₃ / 36) (by linarith) 0 (by rw [norm_zero]; positivity)
    exact (hw x (by linarith [mem_ball_zero_iff.mp hx₃]) he).trans
      (hw 0 (by rw [norm_zero]; positivity) hχ₀).symm
  intro 𝔤 h𝔤 hxm hmem C
  have hm := hmem.self_of_nhds hxm
  let y : Y := fun l ↦ ⟨toFun (χ x) l, h𝔤 (hm l)⟩
  have hy (l) : layerScale L K Ω l.site * ‖(y l : A)‖ < r := by
    have h := (h₄ ϱ (le_of_max_le_right (le_of_max_le_right hϱ)) N K Mc Ω hΩ hn o ho ho'
      x (hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))) l.site l.dir l.dir).1
    have hw := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site
    rw [mul_comm, ← lt_div_iff₀ hw, div_eq_mul_inv]
    refine h.trans_lt (mul_lt_mul_of_pos_right ?_ (inv_pos.mpr hw))
    have hx' : ‖x‖ < 1 := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hh := (lt_div_iff₀ (by positivity : 0 < 1 + B)).mp
      (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [mul_comm] at hh
    exact (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_of_le_one_right hB hx'.le)) (norm_nonneg _)).trans_lt hh
  obtain ⟨hu, eqn⟩ := h₁ (le_of_max_le_left hN) (le_of_max_le_left hϱ) hΩ W
    (hpl _ hε₁) 𝔤 h𝔤 y hy
  refine ⟨y, hm, rfl, fun i b ↦ (hu i b).trans (congrFun (congrFun (hspec x hx₃).1 i) b), ?_⟩
  intro τ hτ hc I J B' _ _ _ _ v P hP hv M D R U z hz
  have hd : DifferentiableAt ℂ (fun u ↦ toFun (χ u)) x :=
    (ScaledSup.equiv S).differentiableAt.comp x (differentiableAt_id.sub
      ((towerFlatVariationalH A L K N Ω o).differentiableAt.comp x
        (han x hx₃).differentiableAt))
  refine eqn τ hτ hc (ScaledSup.equiv S).toLinearEquiv.toLinearMap
    (fun u ↦ toFun (χ u)) x Q.toLinearMap hd rfl hxm ?_ v P hP hv M D R U z hz
  filter_upwards [hmem, isOpen_ball.mem_nhds hx₃] with u hu hu' hmu
  exact ⟨hu hmu, (hspec u hu').1⟩

end LatticeGauge.LargeField
