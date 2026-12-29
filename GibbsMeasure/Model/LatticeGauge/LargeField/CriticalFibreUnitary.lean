/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalFibreChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataSubmersion
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverMinimum

/-!
# Critical fibres in special unitary charts

The logarithmic coordinates at one datum distinguish any two nearby data.
The link coordinates are immersive. Together these facts transfer local separation
on a submersion chart to the original configuration space.
-/

@[expose] public section

open Filter Topology Function Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On a neighbourhood of a given special unitary matrix, traceless logarithms
after translation by its inverse separate every pair of matrices. -/
theorem exists_injOn_tracelessPart_seriesLog_star_mul (v : specialUnitaryGroup n ℂ) :
    ∃ t ∈ 𝓝 v, Set.InjOn (fun w : specialUnitaryGroup n ℂ ↦ tracelessPart n
      (selfAdjointPartL ℝ (Matrix n n ℂ) ((-I) • seriesLog ℂ
        (star (v : Matrix n n ℂ) * (w : Matrix n n ℂ))))) t := by
  let t := {w : specialUnitaryGroup n ℂ |
    ‖star (v : Matrix n n ℂ) * (w : Matrix n n ℂ) - 1‖ < 2 / (5 * (Fintype.card n + 1))}
  have h (w) (hw : w ∈ t) :
      expTracelessPart (tracelessToSelfAdjoint n (tracelessPart n (selfAdjointPartL ℝ
        (Matrix n n ℂ) ((-I) • seriesLog ℂ (star (v : Matrix n n ℂ) * (w : Matrix n n ℂ)))))) =
          v⁻¹ * w := by
    obtain ⟨h₁, h₂⟩ := le_two_div_five_and_mul_card_lt (n := n) (norm_nonneg _) hw
    rw [expTracelessPart_tracelessToSelfAdjoint_tracelessPart]
    exact expTracelessPart_selfAdjointPartL_seriesLog (g := v⁻¹ * w) h₁ h₂
  refine ⟨t, ?_, fun x hx y hy he ↦ mul_left_cancel ((h x hx).symm.trans
    ((congrArg (fun z ↦ expTracelessPart (tracelessToSelfAdjoint n z)) he).trans (h y hy)))⟩
  have hc : ContinuousAt (fun w : specialUnitaryGroup n ℂ ↦
      ‖star (v : Matrix n n ℂ) * (w : Matrix n n ℂ) - 1‖) v :=
    ((continuousAt_const.mul continuous_subtype_val.continuousAt).sub continuousAt_const).norm
  have h0 : ‖star (v : Matrix n n ℂ) * v - 1‖ < 2 / (5 * (Fintype.card n + 1)) := by
    rw [Unitary.star_mul_self_of_mem (mem_specialUnitaryGroup_iff.1 v.2).1, sub_self, norm_zero]
    positivity
  exact hc.eventually (gt_mem_nhds h0)

/-- The logarithmic data coordinates are analytic and preserve equality of nearby
fibres, for arbitrary finite families of special unitary values. -/
theorem analyticAt_tracelessPart_seriesLog_pi {X κ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Fintype κ] {β : κ → Type*} [∀ i, Fintype (β i)]
    {F : X → (i : κ) → β i → specialUnitaryGroup n ℂ} {a : X}
    (hF : AnalyticAt ℝ (fun x i b ↦ (F x i b : Matrix n n ℂ)) a) :
    let G := fun x i b ↦ tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ)
      ((-I) • seriesLog ℂ (star (F a i b : Matrix n n ℂ) * (F x i b : Matrix n n ℂ))))
    AnalyticAt ℝ G a ∧ ∃ t ∈ 𝓝 a, ∀ x ∈ t, ∀ y ∈ t, F x = F y ↔ G x = G y := by
  intro G
  have hh (i : κ) (b : β i) : AnalyticAt ℝ (fun x ↦ (F x i b : Matrix n n ℂ)) a :=
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hF i) b
  constructor
  · refine analyticAt_pi_iff.2 fun i ↦ analyticAt_pi_iff.2 fun b ↦ ?_
    have hl : AnalyticAt ℝ (seriesLog ℂ (𝔸 := Matrix n n ℂ)) 1 :=
      (seriesLog_spec (B := Matrix n n ℂ)).1.restrictScalars
    have h1 : star (F a i b : Matrix n n ℂ) * F a i b = (1 : Matrix n n ℂ) :=
      Unitary.star_mul_self_of_mem (mem_specialUnitaryGroup_iff.1 (F a i b).2).1
    let P := (tracelessPart n).comp ((selfAdjointPartL ℝ (Matrix n n ℂ)).comp
      ((-I) • ContinuousLinearMap.id ℝ (Matrix n n ℂ)))
    have hp := (analyticAt_const (v := star (F a i b : Matrix n n ℂ))).mul (hh i b)
    have hlog := hl.comp_of_eq hp h1
    have hcoord := (P.analyticAt _).comp hlog
    exact hcoord
  · choose s hs hi using fun i b ↦ exists_injOn_tracelessPart_seriesLog_star_mul (F a i b)
    refine ⟨{x | ∀ i b, F x i b ∈ s i b}, ?_, ?_⟩
    · refine eventually_all.mpr fun i ↦ eventually_all.mpr fun b ↦ ?_
      have hc : ContinuousAt (fun x ↦ F x i b) a :=
        IsInducing.subtypeVal.continuousAt_iff.mpr (hh i b).continuousAt
      exact hc.eventually (hs i b)
    · intro x hx y hy
      exact ⟨fun h ↦ by unfold G; rw [h], fun h ↦ funext fun i ↦ funext fun b ↦
        hi i b (hx i b) (hy i b) (congrFun (congrFun h i) b)⟩

/-- The derivative of the left exponential chart on link matrices is injective. -/
theorem injective_fderiv_coe_expTracelessPart_mul {Λ : Type*} [Finite Λ]
    (U : Λ → specialUnitaryGroup n ℂ) :
    Injective (fderiv ℝ (fun (x : Λ → tracelessSelfAdjoint n) l ↦
      ((expTracelessPart (tracelessToSelfAdjoint n (x l)) * U l : specialUnitaryGroup n ℂ) :
        Matrix n n ℂ)) 0) := by
  rw [(hasStrictFDerivAt_coe_expTracelessPart_mul_zero U).hasFDerivAt.fderiv]
  intro x y h
  funext l
  have e : (I • (x l : Matrix n n ℂ)) * U l = (I • (y l : Matrix n n ℂ)) * U l := congrFun h l
  have e' := congrArg (· * star (U l : Matrix n n ℂ)) e
  rw [Matrix.mul_assoc, Matrix.mul_assoc,
    Unitary.mul_star_self_of_mem (mem_specialUnitaryGroup_iff.1 (U l).2).1, mul_one, mul_one] at e'
  exact Subtype.ext (smul_right_injective _ I_ne_zero e')

end Matrix.specialUnitaryGroup

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]
local notation "E" => LatticeLink (ι → ZMod (towerSize L N K)) ι
local notation "A" => Matrix n n ℂ

/-- Smoothness of the Wilson action along arbitrary families of link matrices. -/
theorem contDiffAt_domainWilsonAction_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → LevelField ι n L N K} {x : X} {r : WithTop ℕ∞}
    (h : ContDiffAt ℝ r (fun x l ↦ (F x l : A)) x)
    (Y : Set (ι → ZMod (towerSize L N K))) :
    ContDiffAt ℝ r (fun x ↦ domainWilsonAction Y (F x)) x := by
  classical
  have tr : ContDiff ℝ r (fun Z : A ↦ Z.trace) :=
    (LinearMap.toContinuousLinearMap
      ((Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ)).contDiff
  have hf (l : E) : ContDiffAt ℝ r (fun y ↦ (F y l : A)) x := contDiffAt_pi.mp h l
  unfold domainWilsonAction
  refine ContDiffAt.sum fun p _ ↦ ?_
  split_ifs
  · simp only [normalizedWilsonEnergy, plaquetteHolonomy, squareHolonomy,
      toUnitaryLevelField, ← Unitary.star_eq_inv, Submonoid.coe_mul, Unitary.coe_star,
      Matrix.specialUnitaryGroup.coe_toUnitary]
    have hre : ContDiff ℝ r Complex.re := Complex.reCLM.contDiff
    have hstar (l : E) : ContDiffAt ℝ r (fun y ↦ star (F y l : A)) x :=
      (starL' ℝ : A ≃L[ℝ] A).contDiff.contDiffAt.comp _ (hf l)
    exact contDiffAt_const.sub (hre.contDiffAt.comp _
      (contDiffAt_const.mul (tr.contDiffAt.comp _
        ((((hf _).mul (hf _)).mul (hstar _)).mul (hstar _)))))
  · exact contDiffAt_const

open Matrix.specialUnitaryGroup
local notation "J" => (fun (W : LevelField ι n L N K) (l : E) ↦ (W l : A))

/-- Near any flat configuration, the critical points fixed by `P` are unique at
each prescribed datum. Only its variation on the central fibre enters the bound. -/
theorem exists_unique_critical_near_flat [Nonempty n] (hL : 2 ≤ L)
    {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hsep : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ)
    (U : LevelField ι n L N K) (hU : ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1)
    {P : (E → A) → E → A} (hP : ContDiffAt ℝ 1 P (J U)) {B : ℝ}
    (hq : ∀ᶠ W in 𝓝 U, mixedData Ω W = mixedData Ω U →
      ‖P (J W) - P (J U)‖ ^ 2 ≤ B * levelWilsonAction W) :
    ∃ s ∈ 𝓝 U, ∀ V ∈ s, ∀ W ∈ s, ∀ Φ, J V = P (J V) → J W = P (J W) →
      IsCriticalConfiguration J (domainWilsonAction Set.univ) (mixedData Ω) Set.univ Φ V →
      IsCriticalConfiguration J (domainWilsonAction Set.univ) (mixedData Ω) Set.univ Φ W →
      V = W := by
  let Ψ := fun (x : E → Matrix.tracelessSelfAdjoint n) (l : E) ↦
    expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l
  have h0 : Ψ 0 = U := by funext l; simp [Ψ, expTracelessPart_zero]
  have hΨ : ContDiffAt ℝ 2 (J ∘ Ψ) 0 :=
    contDiffAt_pi.mpr fun l ↦ (analyticAt_coe_expTracelessPart_mul_apply U l 0).contDiffAt
  have hc : ContinuousAt Ψ 0 := continuousAt_pi.mpr fun l ↦
    IsInducing.subtypeVal.continuousAt_iff.mpr (contDiffAt_pi.mp hΨ l).continuousAt
  have ht : Tendsto Ψ (𝓝 0) (𝓝 U) := h0 ▸ hc.tendsto
  obtain ⟨a, ha, H⟩ := exists_analyticAt_mixedData_expTracelessPart_mul (ι := ι) (n := n) hL
  have han := H N K M ϱ Ω hΩ hsep U 0 le_rfl ha.le (fun q ↦ by simp [hU])
  obtain ⟨hG, hfib⟩ := analyticAt_tracelessPart_seriesLog_pi (F := fun x i b ↦
    mixedData Ω (Ψ x) i b) han
  rw [h0] at hG hfib
  obtain ⟨b, hb, H'⟩ :=
    exists_hasStrictFDerivAt_tracelessPart_seriesLog_mixedData_surjective (ι := ι) (n := n) hL
  obtain ⟨D, hd, hs⟩ := H' N K M ϱ Ω hΩ hsep U 0 le_rfl hb.le (fun q ↦ by simp [hU])
  have hu : ContDiffAt ℝ 1 (P ∘ J ∘ Ψ) 0 := by
    rw [← h0] at hP
    exact hP.comp _ (hΨ.of_le (by norm_num))
  have hq' : ∀ᶠ x in 𝓝 0, mixedData Ω (Ψ x) = mixedData Ω (Ψ 0) →
      ‖P (J (Ψ x)) - P (J (Ψ 0))‖ ^ 2 ≤ B * (domainWilsonAction Set.univ (Ψ x) -
        domainWilsonAction Set.univ (Ψ 0)) := by
    filter_upwards [ht.eventually hq] with x hx
    rwa [h0, domainWilsonAction_univ, domainWilsonAction_univ,
      levelWilsonAction_eq_zero_of_forall hU, sub_zero]
  obtain ⟨s, hs', Hs⟩ := exists_unique_critical_of_submersion (Ψ := Ψ) (a := 0)
    (j := J) (S := domainWilsonAction Set.univ) (M := mixedData Ω) (R := Set.univ)
    (contDiffAt_domainWilsonAction_comp (F := Ψ) hΨ Set.univ) (hΨ.of_le (by norm_num))
    (fun _ _ h ↦ injective_fderiv_coe_expTracelessPart_mul U (h.trans (map_zero _).symm))
    (hu.hasStrictFDerivAt_fderiv one_ne_zero) hq'
    (Eventually.of_forall fun _ ↦ trivial) hG.contDiffAt hd.hasFDerivAt hs hfib
  obtain ⟨ch, O, hch, hch0, hO, hinv⟩ := exists_localInverse_expTracelessPart_mul U
  have hj : ContinuousAt J U :=
    (continuous_pi fun l ↦ continuous_subtype_val.comp (continuous_apply l)).continuousAt
  have hnear : ∀ᶠ W in 𝓝 U, ch (J W) ∈ s ∧ Ψ (ch (J W)) = W := by
    rw [← hch0] at hs'
    filter_upwards [hj.eventually (hch.continuousAt.eventually hs'), hj.eventually hO]
      with W hw ho
    exact ⟨hw, hinv W ho⟩
  refine ⟨_, hnear, ?_⟩
  rintro V ⟨hv, hv'⟩ W ⟨hw, hw'⟩ Φ
  have hh := Hs _ hv _ hw Φ
  simp only [comp_apply, hv', hw'] at hh
  exact fun a b c d ↦ hv'.symm.trans ((congrArg Ψ (hh a b c d)).trans hw')

end LatticeGauge.LargeField
