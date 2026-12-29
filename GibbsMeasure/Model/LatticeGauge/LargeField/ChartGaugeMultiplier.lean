/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeCoordinates
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSupScale
public import GibbsMeasure.Mathlib.Algebra.Star.UnitaryConjRep

/-!
# Multiplication and the divergence remainder in the gauge equation

The multiplier on the divergence space acts independently on each colour fibre. Its norm
estimate is independent of the positive site weights. The analysis functionals act on the
ambient algebra, since a chart derivative need not preserve the chosen real subspace.
-/

@[expose] public section

open Finset Complex NormedSpace

namespace LatticeGauge

variable {A κ X : Type*} [CStarAlgebra A] [Fintype κ] {𝔤 : Submodule ℝ A}

/-- Synthesis, sitewise application and analysis on the weighted divergence space. The
same bound applies to differences since the multiplier depends linearly on the operator. -/
theorem exists_scaledSup_colourMultiplier (b : Module.Basis κ ℝ 𝔤) (p : κ → A →L[ℂ] ℂ)
    [Fintype X] (S : Finset X) [DecidablePred (· ∈ S)]
    (Y : ScaledSupData ℂ {q : X × κ // q.1 ∈ S} Empty ℂ)
    (hw : ∀ (x : X) (hx : x ∈ S) (i j : κ), Y.weight ⟨(x, i), hx⟩ = Y.weight ⟨(x, j), hx⟩) :
    ∃ V : (X → A →L[ℂ] A) →ₗ[ℂ] (ScaledSup Y →L[ℂ] ScaledSup Y),
      (∀ T u q, ScaledSup.toFun (V T u) q = p q.1.2
        (T q.1.1 (∑ i, ScaledSup.toFun u ⟨(q.1.1, i), q.2⟩ • (b i : A)))) ∧
      ∀ T t, 0 ≤ t → (∀ x, ‖T x‖ ≤ t) →
        ‖V T‖ ≤ (∑ i, ‖p i‖) * (∑ i, ‖(b i : A)‖) * t := by
  let F (T : X → A →L[ℂ] A) : ScaledSup Y →ₗ[ℂ] ScaledSup Y :=
    { toFun := fun u ↦ ScaledSup.ofFun Y fun q ↦ p q.1.2
        (T q.1.1 (∑ i, ScaledSup.toFun u ⟨(q.1.1, i), q.2⟩ • (b i : A)))
      map_add' := by
        intro u v
        apply congrArg (ScaledSup.ofFun Y)
        funext q
        simp only [ScaledSup.toFun_add, Pi.add_apply, add_smul, sum_add_distrib, map_add]
        rfl
      map_smul' := by
        intro c u
        apply congrArg (ScaledSup.ofFun Y)
        funext q
        simp only [ScaledSup.toFun_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum,
          map_smul, RingHom.id_apply]
        rfl }
  have bound (T : X → A →L[ℂ] A) (t : ℝ) (ht : 0 ≤ t) (hT : ∀ x, ‖T x‖ ≤ t)
      (u : ScaledSup Y) :
      ‖F T u‖ ≤ (∑ i, ‖p i‖) * (∑ i, ‖(b i : A)‖) * t * ‖u‖ := by
    refine (ScaledSup.norm_le_iff (by positivity)).2 ⟨?_, fun j ↦ isEmptyElim j⟩
    rintro ⟨⟨x, a⟩, hx⟩
    let y := ∑ i, ScaledSup.toFun u ⟨(x, i), hx⟩ • (b i : A)
    let w := Y.weight ⟨(x, a), hx⟩
    have hw₀ : 0 ≤ w := (Y.weight_pos _).le
    have hy : w * ‖y‖ ≤ (∑ i, ‖(b i : A)‖) * ‖u‖ := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw₀).trans ?_
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, ← mul_assoc, mul_comm _ ‖(b i : A)‖]
      unfold w
      rw [hw x hx a i]
      exact mul_le_mul_of_nonneg_left (ScaledSup.weight_mul_norm_le u _) (norm_nonneg _)
    change w * ‖p a (T x y)‖ ≤ _
    have hp := single_le_sum (f := fun i ↦ ‖p i‖) (fun i _ ↦ norm_nonneg _) (mem_univ a)
    calc
      _ ≤ w * (‖p a‖ * (‖T x‖ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left (((p a).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((T x).le_opNorm y) (norm_nonneg _))) hw₀
      _ = ‖p a‖ * ‖T x‖ * (w * ‖y‖) := by ring
      _ ≤ (∑ i, ‖p i‖) * t * ((∑ i, ‖(b i : A)‖) * ‖u‖) := by gcongr; exact hT x
      _ = _ := by ring
  let V (T : X → A →L[ℂ] A) := ScaledSup.mkCLM (F T) _
    (bound T ‖T‖ (norm_nonneg _) (norm_le_pi_norm T))
  refine ⟨{ toFun := V, map_add' := ?_, map_smul' := ?_ }, fun _ _ _ ↦ rfl, ?_⟩
  · intro T U
    apply ContinuousLinearMap.ext
    intro u
    apply congrArg (ScaledSup.ofFun Y)
    funext q
    simp only [V, ScaledSup.mkCLM_apply, F, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      add_apply, map_add]
    rfl
  · intro c T
    apply ContinuousLinearMap.ext
    intro u
    apply congrArg (ScaledSup.ofFun Y)
    funext q
    simp only [V, ScaledSup.mkCLM_apply, F, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      smul_apply, map_smul, RingHom.id_apply]
    rfl
  · intro T t ht hT
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (bound T t ht hT)

variable (A) in
/-- The full source term of the gauge equation is Lipschitz. The small parameter controls
both the link data and the weighted divergence of the original field. The derivative loss
is exactly one weighted difference of the gauge parameter. -/
theorem exists_weighted_norm_backgroundDivergence_add_fderiv_sub_le :
    ∃ ρ > 0, ∃ C ≥ 0, ∀ {ι X : Type*} [Fintype ι] [AddCommGroup X]
      (e : ι → X) (W : LatticeLink X ι → unitary A)
      (A₁ A' B' : LatticeLink X ι → selfAdjoint A) (s t : X → selfAdjoint A)
      (w : X → ℝ) (v : LatticeLink X ι → ℝ) (L T D : ℝ),
      twistField W A' = gaugeTransform LatticeLink.site (LatticeLink.target e)
        (fun x ↦ selfAdjoint.expUnitary (-s x)) (twistField W A₁) →
      twistField W B' = gaugeTransform LatticeLink.site (LatticeLink.target e)
        (fun x ↦ selfAdjoint.expUnitary (-t x)) (twistField W A₁) →
      0 ≤ L → 0 ≤ T → T ≤ ρ → (∀ l, 1 ≤ v l) →
      (∀ x, ‖(s x : A)‖ ≤ ρ) → (∀ x, ‖(t x : A)‖ ≤ ρ) →
      (∀ l, ‖(A' l : A)‖ ≤ 2 * T) → (∀ l, ‖(B' l : A)‖ ≤ 2 * T) →
      (∀ l, v l * (‖(A₁ l : A)‖ + ‖(gaugeDirection e W s l : A)‖ +
        ‖(gaugeDirection e W t l : A)‖) ≤ T) →
      (∀ l, v l * ‖(gaugeDirection e W s l : A) - (gaugeDirection e W t l : A)‖ ≤ D) →
      ∀ x, 0 ≤ w x → (∀ μ, w x ≤ L * v ⟨x - e μ, μ⟩) → (∀ μ, w x ≤ L * v ⟨x, μ⟩) →
      w x ^ 2 * ‖backgroundDivergence e W A₁ x‖ ≤ T → ‖(s x : A) - (t x : A)‖ ≤ D →
      w x ^ 2 * ‖(backgroundDivergence e W A' x +
        fderiv ℂ (fun h ↦ linkChart (-(s x : A)) 0 (-((s x : A) + h))) 0
          (backgroundDivergence e W (gaugeDirection e W s) x)) -
        (backgroundDivergence e W B' x +
        fderiv ℂ (fun h ↦ linkChart (-(t x : A)) 0 (-((t x : A) + h))) 0
          (backgroundDivergence e W (gaugeDirection e W t) x))‖ ≤
        (C * Fintype.card ι * (4 * L ^ 2) + 2 * Real.exp 2) * T * D := by
  obtain ⟨r, hr, C, hC, h⟩ := exists_weighted_norm_backgroundDivergence_gaugeTransform_sub_sub_le A
  refine ⟨min (r / 2) 1, by positivity, C, hC, ?_⟩
  intro ι X _ _ e W A₁ A' B' s t w v L T D hs ht hL hT hTr hv hsr htr hA hB hsum hD
    x hw hi ho hδ hd
  have hT1 := le_trans hTr (min_le_right _ _)
  have hT2 : 2 * T ≤ r := by linarith [le_trans hTr (min_le_left _ _)]
  have hrr : min (r / 2) 1 ≤ r := (min_le_left _ _).trans (by linarith)
  have hτ (l) : ‖(A₁ l : A)‖ + ‖(gaugeDirection e W s l : A)‖ +
      ‖(gaugeDirection e W t l : A)‖ ≤ r :=
    (le_mul_of_one_le_left (by positivity) (hv l)).trans ((hsum l).trans (hTr.trans hrr))
  have hF := h e W A₁ A' B' s t hs ht (fun y ↦ (hsr y).trans hrr)
    (fun y ↦ (htr y).trans hrr) (fun l ↦ (hA l).trans hT2) (fun l ↦ (hB l).trans hT2)
    hτ w v L T D x hw hL hi ho hsum hD
  have hD₀ := (norm_nonneg _).trans hd
  have hm : max ‖(s x : A)‖ ‖(t x : A)‖ ≤ 1 :=
    (max_le (hsr x) (htr x)).trans (min_le_right _ _)
  have hE := norm_exp_I_conj_sub_le (s x : A) (t x : A) (backgroundDivergence e W A₁ x)
  have alg (a b c d f g : A) :
      a + b - (c + d) = ((a - f + b) - (c - g + d)) + (f - g) := by abel
  rw [alg _ _ _ _ (exp (-(I • (s x : A))) * backgroundDivergence e W A₁ x *
    exp (I • (s x : A))) (exp (-(I • (t x : A))) * backgroundDivergence e W A₁ x *
    exp (I • (t x : A)))]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add, add_mul, add_mul]
  refine add_le_add (hF.trans ?_) ((mul_le_mul_of_nonneg_left hE (sq_nonneg _)).trans ?_)
  · have hs2 : T ^ 2 ≤ T := by nlinarith
    calc
      _ ≤ C * Fintype.card ι * (2 * L ^ 2 * T * D + 2 * L ^ 2 * T * D) := by gcongr
      _ = _ := by ring
  · rw [mul_left_comm, mul_comm _ (w x ^ 2 * _)]
    have he : Real.exp (2 * max ‖(s x : A)‖ ‖(t x : A)‖) ≤ Real.exp 2 :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      _ ≤ T * (2 * Real.exp 2 * D) := by gcongr
      _ = _ := by ring

end LatticeGauge
