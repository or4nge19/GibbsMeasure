/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionPairTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthNormaliser
public import GibbsMeasure.Model.LatticeGauge.LargeField.NormaliserReturn
public import GibbsMeasure.Model.LatticeGauge.NewAverageNormaliser
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeFixing
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ArgAnalytic

/-!
# Joint analyticity of the normaliser quotient

The incoming field and the fine gauge may vary together. Pull the normaliser
back twice through the fine exponential chart, once for each field. The loop
condition is local to the backward cone of the requested site.
-/

@[expose] public section

open Finset Filter Topology NormedSpace

namespace LatticeGauge

variable {ι A E : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {L N K : ℕ} [NeZero L] [NeZero N]

local notation "X" => ι → ZMod (towerSize L N K)

/-- Every analytic family through the background can be expressed in the fine
chart near the base point, with zero initial logarithm. -/
theorem exists_analyticAt_twistField_eq_eventually
    (U : LatticeLink X ι → unitary A) {V : E → LatticeLink X ι → unitary A} {x : E}
    (hV : ∀ l, AnalyticAt ℝ (fun y ↦ (V y l : A)) x) (h₀ : V x = U) :
    ∃ Y : E → FineField ι A L N K, AnalyticAt ℝ Y x ∧ Y x = 0 ∧
      ∀ᶠ y in 𝓝 x, twistField U (Y y) = V y := by
  obtain ⟨r, hr, harg⟩ := Unitary.exists_analyticAt_coe_argSelfAdjoint (P := E) (A := A)
  refine ⟨fun y l ↦ Unitary.argSelfAdjoint (V y l * star (U l)), ?_, ?_, ?_⟩
  · refine analyticAt_pi_iff.mpr fun l ↦ AnalyticAt.of_coe_selfAdjoint (harg ?_ ?_)
    · simp only [Submonoid.coe_mul]
      exact (hV l).mul analyticAt_const
    · simpa [h₀] using hr
  · funext l
    simpa [h₀, selfAdjoint.expUnitary_zero] using
      argSelfAdjoint_expUnitary (A := A) (x := 0) (by simpa using Real.pi_pos)
  · have hsmall : ∀ᶠ y in 𝓝 x, ∀ l, ‖(V y l : A) - U l‖ < 2 := by
      refine eventually_all.mpr fun l ↦ ?_
      exact ((hV l).continuousAt.sub continuousAt_const).norm.eventually
        (gt_mem_nhds (by simp [h₀]))
    filter_upwards [hsmall] with y hy
    funext l
    change selfAdjoint.expUnitary (Unitary.argSelfAdjoint (V y l * star (U l))) * U l = V y l
    rw [Unitary.expUnitary_eq_mul_inv _ _ (hy l), mul_assoc, Unitary.star_mul_self, mul_one]

/-- At the background the normaliser quotient and its logarithm are analytic
jointly in the fine links and gauge, for arbitrary analytic parameters. -/
theorem exists_analyticAt_localLog_towerNormalizerQuotient (A : Type*) [CStarAlgebra A]
    (ι : Type*) [Fintype ι] [LinearOrder ι] :
    ∃ r > 0, ∀ (L N K : ℕ) [NeZero L] [NeZero N],
    ∀ {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      {i : ℕ}, i ≤ K → ∀ z : ι → ZMod (towerSize L N i),
    (∀ j, i + 1 ≤ j → j < K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, towerIndex L N j i c.site = z →
      towerIndex L N j i (c.target (Pi.single · 1)) = z → ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (V : E → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (u : E → (ι → ZMod (towerSize L N K)) → unitary A) (x : E),
    V x = U → u x = 1 → (∀ l, AnalyticAt ℝ (fun y ↦ (V y l : A)) x) →
    (∀ a, AnalyticAt ℝ (fun y ↦ (u y a : A)) x) →
    let T := fun y ↦ (towerNormalizerQuotient F U (u y) (V y) i z : A)
    AnalyticAt ℝ T x ∧ AnalyticAt ℝ (fun y ↦ localLog ℂ A (T y)) x := by
  obtain ⟨r, hr, harg⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  refine ⟨r, hr, ?_⟩
  intro L N K _ _ F hF U i hi z hloop E _ _ V u x hV₀ hu₀ hV hu T
  have hn := analyticAt_coe_towerNewNormalizer_of_arg F U hF (fun hf h₀ ↦ harg hf h₀)
    hi z hloop
  have pull (W : E → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (hW : ∀ l, AnalyticAt ℝ (fun y ↦ (W y l : A)) x) (h₀ : W x = U) :
      AnalyticAt ℝ (fun y ↦ (towerNewNormalizer F U (W y) i z : A)) x := by
    obtain ⟨Y, hY, hY₀, he⟩ := exists_analyticAt_twistField_eq_eventually U hW h₀
    refine (hn.comp_of_eq hY hY₀).congr ?_
    filter_upwards [he] with y hy
    simp only [Function.comp_apply, hy]
  let W := fun y ↦ gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
    (u y) (V y)
  have hW (l) : AnalyticAt ℝ (fun y ↦ (W y l : A)) x := by
    simp only [W, gaugeTransform_apply, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    exact ((hu _).mul (hV l)).mul
      (((starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _).comp (hu _))
  have hT : AnalyticAt ℝ T x := by
    have h := pull W hW (by simp [W, hu₀, hV₀])
    simp only [T, towerNormalizerQuotient, Pi.mul_apply, Pi.inv_apply, levelGaugeN_eq _ hi,
      Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    exact ((((starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _).comp h).mul
      (hu _)).mul (pull V hV hV₀)
  have he : T x = 1 := by
    simp [T, hV₀, hu₀, towerNormalizerQuotient, levelGaugeN_eq _ hi]
  have hlog : AnalyticAt ℝ (localLog ℂ A) 1 := (localLog_spec ℂ A).1.restrictScalars
  exact ⟨hT, hlog.comp_of_eq hT he⟩

open Complex

/-- The strict derivative in the fine gauge is the transported mean.
This uses only the equal-field estimate on a fixed finite tower. -/
theorem hasStrictFDerivAt_localLog_towerNormalizerQuotient
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ} (hj : j ≤ K)
    (y : ι → ZMod (towerSize L N j)) :
    let T := fun s : (ι → ZMod (towerSize L N K)) → selfAdjoint A ↦ towerNormalizerQuotient F U
      (fun x ↦ selfAdjoint.expUnitary (-s x)) U j y
    ∃ D : ((ι → ZMod (towerSize L N K)) → selfAdjoint A) →L[ℝ] A,
      (∀ s, D s = (towerGaugeAverage F U j s y : A)) ∧
      HasStrictFDerivAt (fun s ↦ I • localLog ℂ A (T s : A)) D 0 := by
  intro T
  let E := (ι → ZMod (towerSize L N K)) → selfAdjoint A
  have bound (s : E) (x) : ‖(s x : A)‖ ≤ ‖s‖ := norm_le_pi_norm s x
  let M : E →ₗ[ℝ] A :=
    ((selfAdjoint.submodule ℝ A).subtype).comp
      ((LinearMap.proj y).comp (towerGaugeAverage F U j))
  refine ⟨M.mkContinuous 1 (fun s ↦ by
    rw [one_mul]; exact norm_towerGaugeAverage_le hF U (bound s) hj y), fun _ ↦ rfl, ?_⟩
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  have ht : Tendsto (fun p : E × E ↦ (-p.1, -p.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa using (show Continuous (fun p : E × E ↦ (-p.1, -p.2)) by fun_prop).tendsto (0, 0)
  filter_upwards [ht.eventually
    (eventually_norm_sub_towerNormalizerQuotient_le hF U hj y hη)] with p hp
  change ‖I • localLog ℂ A (T p.1 : A) - I • localLog ℂ A (T p.2 : A) -
    (towerGaugeAverage F U j (p.1 - p.2) y : A)‖ ≤ η * ‖p.1 - p.2‖
  change ‖(I • localLog ℂ A (T p.1 : A) + (towerGaugeAverage F U j (-p.1) y : A)) -
    (I • localLog ℂ A (T p.2 : A) + (towerGaugeAverage F U j (-p.2) y : A))‖ ≤
      η * ‖-p.1 - -p.2‖ at hp
  rw [neg_sub_neg, norm_sub_rev p.2 p.1] at hp
  simp only [map_neg, Pi.neg_apply, NegMemClass.coe_neg] at hp
  rw [map_sub, Pi.sub_apply, AddSubgroupClass.coe_sub]
  exact le_trans (le_of_eq (by congr 1; abel)) hp

end LatticeGauge
