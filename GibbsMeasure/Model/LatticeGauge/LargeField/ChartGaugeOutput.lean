/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeBranch
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeAnalytic

/-!
# The two logarithms at a displaced gauge

At a solution the quotient is the target, so the distance of the target
from the identity controls both logarithms in the contour residual. The
incoming and transformed link bounds put both normalisers on branch.
-/

@[expose] public section

open Finset Complex NormedSpace Metric

namespace LatticeGauge

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- Joint analyticity of the outgoing chart and the contour residual at a point
where the retained quotients agree with the prescribed target. -/
theorem exists_analyticAt_normalisedLandauStep_output (A : Type*) [CStarAlgebra A]
    [FiniteDimensional ℂ A] [Nontrivial A] (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0, ∃ δ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (U : LatticeLink X ι → unitary A)
      {D : (LatticeLink X ι → unitary A) → LatticeLink X ι → A} {α : ℝ} {e : ℕ → ℝ},
    0 ≤ α → α ≤ ε → U ∈ domainRegularSet (Pi.single · 1) D L (fun _ ↦ α) e Ω K Set.univ →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (B : E → FineField ι A L N K) (s : E → X → selfAdjoint A)
      (R₀ : E → (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A)
      (x : E) (Y : FineField ι A L N K),
    let V := fun t ↦ twistField U (B t)
    let u := fun t a ↦ selfAdjoint.expUnitary (-s t a)
    let W := fun t ↦ gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (u t) (V t)
    let T := fun t ↦ towerNormalizerQuotient contourFamily U (u t) (V t)
    let r := fun v : unitary A ↦ I • localLog ℂ A (v : A)
    twistField U Y = W x →
    (∀ l, layerScale L K Ω l.site * ‖(B x l : A)‖ ≤ τ) →
    (∀ l, layerScale L K Ω l.site * ‖(Y l : A)‖ ≤ τ) →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, T x i z = R₀ x i z) →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, ‖(R₀ x i z : A) - 1‖ < δ) →
    AnalyticAt ℝ B x → AnalyticAt ℝ s x →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, AnalyticAt ℝ (fun t ↦ (R₀ t i z : A)) x) →
    AnalyticAt ℝ (fun t l ↦ Unitary.argSelfAdjoint (W t l * (U l)⁻¹)) x ∧
    ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      AnalyticAt ℝ (fun t ↦ r (T t i z) - r (R₀ t i z)) x := by
  obtain ⟨ν, ρ, ε, hε, b, hb, branch⟩ :=
    exists_analyticAt_coe_towerNewNormalizer_of_regular (ι := ι) A hL
  obtain ⟨a, ha, harg⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  obtain ⟨δ, hδ, hlog, _⟩ := exists_ball_localLog_unitary A
  refine ⟨ν, ρ, ε, hε, min b (a / 2), by positivity, δ, hδ, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X U D α e hα hε' hreg E _ _ B s R₀ x Y V u W T r
    he hB hY hT hδ' h₁ h₂ h₃
  have hV (l) : AnalyticAt ℝ (fun t ↦ (V t l : A)) x :=
    (analyticAt_coe_twistField U l _).comp h₁
  have hu (z) : AnalyticAt ℝ (fun t ↦ (u t z : A)) x := by
    have hc : AnalyticAt ℝ (fun y : X → selfAdjoint A ↦ coordL A z y) (s x) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X → selfAdjoint A) (F := A)
        (coordL A z) _
    exact (exp_analytic (𝕂 := ℝ) _).comp ((hc.comp h₂).fun_neg.fun_const_smul (c := I))
  have hW (l) : AnalyticAt ℝ (fun t ↦ (W t l : A)) x := by
    simp only [W, gaugeTransform_apply, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    exact ((hu _).mul (hV l)).mul
      (((starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _).comp (hu _))
  constructor
  · refine analyticAt_pi_iff.mpr fun l ↦ AnalyticAt.of_coe_selfAdjoint (harg ?_ ?_)
    · simp only [Submonoid.coe_mul]
      exact (hW l).mul analyticAt_const
    · rw [← he]
      change ‖((selfAdjoint.expUnitary (Y l) * U l * (U l)⁻¹ : unitary A) : A) - 1‖ < a
      rw [mul_inv_cancel_right]
      have hw : 1 ≤ layerScale L K Ω l.site := one_le_pow₀ (Nat.one_le_cast.mpr (NeZero.pos L))
      exact (Unitary.norm_expUnitary_sub_one_le _).trans_lt
        ((le_mul_of_one_le_left (norm_nonneg _) hw).trans_lt
          ((le_of_le_min_right (hY l)).trans_lt (half_lt_self ha)))
  intro i hi z hz
  have ht : AnalyticAt ℝ (fun t ↦ (T t i z : A)) x := by
    have h := branch hN hϱ hg hΩ U hα hε' hreg (V := W) hW Y he.symm
      (fun l ↦ le_of_le_min_left (hY l)) i hi z hz
    simp only [T, towerNormalizerQuotient, Pi.mul_apply, Pi.inv_apply, levelGaugeN_eq _ hi,
      Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    exact ((((starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _).comp h).mul
      (hu _)).mul (branch hN hϱ hg hΩ U hα hε' hreg (V := V) hV (B x) rfl
        (fun l ↦ le_of_le_min_left (hB l)) i hi z hz)
  have hl : AnalyticAt ℝ (localLog ℂ A) (R₀ x i z : A) :=
    (hlog _ (mem_ball_iff_norm.mpr (hδ' i hi z hz))).restrictScalars
  exact ((hl.comp_of_eq ht (congrArg Subtype.val (hT i hi z hz))).fun_const_smul (c := I)).sub
    ((hl.comp_of_eq (h₃ i hi z hz) rfl).fun_const_smul (c := I))

end LatticeGauge
