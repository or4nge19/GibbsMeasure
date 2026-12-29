/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLevelLinear
public import GibbsMeasure.Model.LatticeGauge.NewAverageNormaliser

/-!
# Linearisation of the relative normaliser at equal fields

At equal incoming and background fields the pair recursion agrees locally with
the gauge average. Its logarithm has the physical (mean) tower derivative.
All neighbourhoods here are for a fixed finite tower.
-/

@[expose] public section

open Finset Filter Topology Complex NormedSpace Metric

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N K : ℕ} [NeZero L] [NeZero N]

local notation "X" => ι → ZMod (towerSize L N K)

variable (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)

/-- Each component of the average of an exponential gauge is analytic at zero. -/
theorem analyticAt_finestGaugeTransformAverage_expGaugeC {i : ℕ} (hi : i ≤ K)
    (z : ι → ZMod (towerSize L N i)) :
    AnalyticAt ℂ (fun ω : X → A ↦
      (finestGaugeTransformAverage F L N K V i (expGaugeC ω) z : A)) 0 := by
  induction hi using Nat.decreasingInduction with
  | self =>
    simp only [finestGaugeTransformAverage_self]
    exact analyticAt_expGauge _ _
  | of_succ j hj ih =>
    obtain ⟨ρ, hρ, ha, -⟩ := exists_ball_localLog A
    simp only [finestGaugeTransformAverage_succ V hj]
    refine analyticAt_gaugeTransformAverage ha _ ih z ?_
    intro q _ Γ _
    erw [expGauge_zero, finestGaugeTransformAverage_one, relTransport_one,
      Units.val_one, sub_self, norm_zero]
    exact hρ

/-- Strict differentiation gives the two-point estimate for the nonlinear error. -/
theorem hasStrictFDerivAt_localLog_finestGaugeTransformAverage (hF : IsContourChoice F)
    {i : ℕ} (hi : i ≤ K) (z : ι → ZMod (towerSize L N i)) :
    HasStrictFDerivAt (fun ω : X → A ↦ -(I • localLog ℂ A
      (finestGaugeTransformAverage F L N K V i (expGaugeC ω) z : A)))
      ((ContinuousLinearMap.proj z).comp (finestGaugeAverageLinear F L N K V i)) 0 := by
  let f := fun ω : X → A ↦ (finestGaugeTransformAverage F L N K V i (expGaugeC ω) z : A)
  have he : f 0 = 1 := by simp [f]
  have ha : AnalyticAt ℂ f 0 := analyticAt_finestGaugeTransformAverage_expGaugeC V hi z
  have hb : AnalyticAt ℂ (localLog ℂ A) (f 0) := he.symm ▸ (localLog_spec ℂ A).1
  have hd : HasFDerivAt (localLog ℂ A) (ContinuousLinearMap.id ℂ A) (f 0) :=
    he.symm ▸ (localLog_spec ℂ A).2.2.1
  have hf := hasFDerivAt_finestGaugeTransformAverage_of_eq_one (K := K) V hF
    (w := expGaugeC) (e₀ := 0) expGauge_zero hasFDerivAt_expGauge_zero i
  have h := ((hd.comp 0 (hasFDerivAt_pi'.mp hf z)).const_smul I).neg
  have hs := ((hb.comp ha).const_smul (c := I)).neg.hasStrictFDerivAt
  rw [h.fderiv] at hs
  refine hs.congr_fderiv ?_
  ext ω
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.proj_apply, map_smul, smul_smul, I_mul_I,
    neg_one_smul, neg_neg]

/-- The relative transports that enter the next average stay on any given branch. -/
theorem eventually_relTransport_finestGaugeTransformAverage {i : ℕ} (hi : i + 1 ≤ K)
    (z : ι → ZMod (towerSize L N i)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ ω : X → A in 𝓝 0, ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ‖(relTransport (Pi.single · 1) (V (i + 1))
        (finestGaugeTransformAverage F L N K V (i + 1) (expGaugeC ω))
        (torusBlockCenter L (towerSize L N i) z) Γ : A) - 1‖ < ρ := by
  let g := fun ω : X → A ↦ finestGaugeTransformAverage F L N K V (i + 1) (expGaugeC ω)
  have hg (x) : AnalyticAt ℂ (fun ω ↦ (g ω x : A)) 0 :=
    analyticAt_finestGaugeTransformAverage_expGaugeC V hi x
  have hinv (x) : AnalyticAt ℂ (fun ω ↦ (((g ω x)⁻¹ : Aˣ) : A)) 0 := by
    have h : AnalyticAt ℂ (Ring.inverse ∘ fun ω ↦ (g ω x : A)) 0 :=
      AnalyticAt.comp (g := Ring.inverse) (analyticAt_inverse (𝕜 := ℂ) (g 0 x)) (hg x)
    exact h.congr (Eventually.of_forall fun ω ↦ by simp)
  refine (eventually_all_finset _).mpr fun q _ ↦ (eventually_all_finset _).mpr fun Γ _ ↦ ?_
  let f := fun ω ↦ (relTransport (Pi.single · 1) (V (i + 1)) (g ω)
    (torusBlockCenter L (towerSize L N i) z) Γ : A)
  have hf : AnalyticAt ℂ f 0 := by
    simp only [f, relTransport, Units.val_mul]
    exact (((hinv _).mul analyticAt_const).mul (hg _)).mul analyticAt_const
  have hf₀ : f 0 = 1 := by
    unfold f g
    erw [expGauge_zero, finestGaugeTransformAverage_one, relTransport_one, Units.val_one]
  exact (hf.continuousAt.sub continuousAt_const).norm.eventually
    (gt_mem_nhds (by simpa [hf₀] using hρ : ‖f 0 - 1‖ < ρ))

/-- At the background itself the relative normaliser coincides near zero with the
ordinary tower gauge average. The input gauge is written with positive exponent. -/
theorem eventually_towerNormalizerQuotient_eq_finestGaugeTransformAverage
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (W : LatticeLink X ι → unitary A)
    {i : ℕ} (hi : i ≤ K) :
    ∀ᶠ s : X → selfAdjoint A in 𝓝 0,
      Unitary.toUnits ∘ towerNormalizerQuotient F W (fun x ↦ selfAdjoint.expUnitary (s x)) W i =
      finestGaugeTransformAverage F L N K
        (fun j ↦ Unitary.toUnits ∘ levelFieldN A L N K W j) i (expGaugeC fun x ↦ (s x : A)) := by
  let U := fun j ↦ Unitary.toUnits ∘ levelFieldN A L N K W j
  induction hi using Nat.decreasingInduction with
  | self =>
    refine Eventually.of_forall fun s ↦ ?_
    rw [towerNormalizerQuotient_self, finestGaugeTransformAverage_self]
    exact funext fun x ↦ Units.ext (by
      simp only [Function.comp_apply, Unitary.val_toUnits_apply, selfAdjoint.expUnitary_coe,
        expGaugeC, coe_expUnit])
  | of_succ i hi ih =>
    obtain ⟨ρ, hρ, hstep⟩ := stepPairGaugeAverage_self (ι := ι) (A := A)
    have ht : Tendsto (fun s : X → selfAdjoint A ↦ fun x ↦ (s x : A)) (𝓝 0) (𝓝 0) :=
      (show Continuous (fun s : X → selfAdjoint A ↦ fun x ↦ (s x : A)) by
        fun_prop).tendsto 0
    have hnear := eventually_all.mpr fun z ↦ ht.eventually
      (eventually_relTransport_finestGaugeTransformAverage (F := F) U hi z hρ)
    filter_upwards [ih, hnear] with s hs h
    rw [towerNormalizerQuotient_succ _ _ _ _ hi, towerNewAverage_self,
      finestGaugeTransformAverage_succ _ hi, ← hs]
    funext z
    apply hstep
    erw [hs]
    exact h z

/-- At equal fields the error in the physical mean has arbitrarily small
two-point constant near zero, for each fixed background and level. -/
theorem eventually_norm_sub_towerNormalizerQuotient_le
    (hF : IsContourChoice F) (W : LatticeLink X ι → unitary A)
    {i : ℕ} (hi : i ≤ K) (z : ι → ZMod (towerSize L N i)) {c : ℝ} (hc : 0 < c) :
    let v := fun s : X → selfAdjoint A ↦ fun x ↦ selfAdjoint.expUnitary (s x)
    let R := fun s ↦ I • localLog ℂ A (towerNormalizerQuotient F W (v s) W i z : A) +
      (towerGaugeAverage F W i s z : A)
    ∀ᶠ t : (X → selfAdjoint A) × (X → selfAdjoint A) in 𝓝 (0, 0),
      ‖R t.1 - R t.2‖ ≤ c * ‖t.1 - t.2‖ := by
  intro v R
  let U := fun j ↦ Unitary.toUnits ∘ levelFieldN A L N K W j
  let w := fun s : X → selfAdjoint A ↦ fun x ↦ (s x : A)
  have ht : Tendsto w (𝓝 0) (𝓝 0) :=
    (show Continuous w by unfold w; fun_prop).tendsto 0
  obtain ⟨S, hS, hD⟩ :=
    (hasStrictFDerivAt_localLog_finestGaugeTransformAverage U hF hi z).approximates_deriv_on_nhds
      (c := ⟨c, hc.le⟩) (Or.inr hc)
  have hG := (ht.eventually (show ∀ᶠ a in 𝓝 0, a ∈ S from hS)).and
    (eventually_towerNormalizerQuotient_eq_finestGaugeTransformAverage F W hi)
  have hf : Tendsto Prod.fst (𝓝 ((0, 0) : (X → selfAdjoint A) × (X → selfAdjoint A)))
      (𝓝 0) := continuousAt_fst
  have hs : Tendsto Prod.snd (𝓝 ((0, 0) : (X → selfAdjoint A) × (X → selfAdjoint A)))
      (𝓝 0) := continuousAt_snd
  filter_upwards [hf.eventually hG, hs.eventually hG] with t hl hm
  let f := fun s ↦ (finestGaugeTransformAverage F L N K U i (expGaugeC (w s)) z : A)
  have h₁ : f t.1 = (towerNormalizerQuotient F W (v t.1) W i z : A) :=
    congrArg Units.val (congrFun hl.2 z).symm
  have h₂ : f t.2 = (towerNormalizerQuotient F W (v t.2) W i z : A) :=
    congrArg Units.val (congrFun hm.2 z).symm
  have hd := hD _ hl.1 _ hm.1
  change ‖-(I • localLog ℂ A (f t.1)) - -(I • localLog ℂ A (f t.2)) -
    finestGaugeAverageLinear F L N K U i (w t.1 - w t.2) z‖ ≤ c * ‖w t.1 - w t.2‖ at hd
  have hn : ‖w t.1 - w t.2‖ ≤ ‖t.1 - t.2‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x ↦ norm_le_pi_norm (t.1 - t.2) x
  rw [h₁, h₂, map_sub, Pi.sub_apply] at hd
  refine le_trans (le_of_eq ?_) (hd.trans (mul_le_mul_of_nonneg_left hn hc.le))
  unfold R
  rw [coe_towerGaugeAverage W hi, coe_towerGaugeAverage W hi, ← norm_neg (_ + _ - _)]
  congr 1
  unfold U w
  abel

end LatticeGauge
