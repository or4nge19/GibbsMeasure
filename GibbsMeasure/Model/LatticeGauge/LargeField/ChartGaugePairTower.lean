/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugePair

/-!
# Holomorphic continuation of the normaliser quotient on a cone

Induction compares the logarithm with transported means. Only the linear means
need an oscillation estimate. On the real slice the exponential is the actual
quotient, including the two normalisers in their original order.
-/

@[expose] public section

open Finset Complex NormedSpace

namespace LatticeGauge

variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A parameter family of exponents with linear averages `Q` extends through all
levels above `S`. The pointwise identification needs only the fine exponential. -/
theorem exists_analyticOnNhd_log_towerNormalizerQuotient (A : Type*) [CStarAlgebra A] :
    ∃ r > 0, ∃ C ≥ 0, ∀ {L N K : ℕ} [NeZero L] [NeZero N]
      {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F →
    ∀ (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
      (S : Finset (ι → ZMod (towerSize L N j))) (D : Set E)
      (Q : (i : ℕ) → (ι → ZMod (towerSize L N i)) → E → A) (σ P B : ℕ → ℝ),
    (∀ i, j ≤ i → i < K → σ i ≤ r ∧ P i + 2 * B (i + 1) ≤ r ∧
      B (i + 1) + C * (σ i + (P i + 2 * B (i + 1))) * (P i + 2 * B (i + 1)) ≤ B i) →
    0 ≤ B K → (∀ y, AnalyticOnNhd ℂ (Q K y) D) →
    (∀ i, j < i → i ≤ K → ∀ y, towerIndex L N i j y ∈ S →
      ∀ x ∈ D, ‖Q i y x‖ + B i ≤ r) →
    (∀ i, j ≤ i → i < K → ∀ z, towerIndex L N i j z ∈ S →
      let c := torusBlockCenter L (towerSize L N i) z
      let g := pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1)) c
      let e := pathEnd (Pi.single · 1) c
      (∀ n ∈ blockOffsets L, ∀ γ ∈ F n, ∃ t : A,
        ((pathHolonomy (Pi.single · 1) (towerNewAverage F U W (i + 1)) c γ *
          (g γ)⁻¹ : unitary A) : A) = exp t ∧ ‖t‖ ≤ σ i) ∧
      ∀ x ∈ D, Q i z x = contourAverage F L
        (fun _ γ ↦ unitaryConj (g γ) (Q (i + 1) (e γ) x)) ∧
        ∀ n ∈ blockOffsets L, ∀ γ ∈ F n,
          ‖unitaryConj (g γ) (Q (i + 1) (e γ) x) - Q (i + 1) c x‖ ≤ P i) →
    ∀ i, j ≤ i → i ≤ K → ∀ z, towerIndex L N i j z ∈ S →
      ∃ f : E → A, AnalyticOnNhd ℂ f D ∧ ∀ x ∈ D, ‖f x - Q i z x‖ ≤ B i ∧
        ∀ w : (ι → ZMod (towerSize L N K)) → unitary A,
          (∀ y, (w y : A) = exp (Q K y x)) →
          exp (f x) = (towerNormalizerQuotient F U w W i z : A) := by
  obtain ⟨r, hr, C, hC, H⟩ :=
    exists_analyticOnNhd_log_stepPairGaugeAverage (ι := ι) (E := E) A
  refine ⟨r, hr, C, hC, ?_⟩
  intro L N K _ _ F hF U W j S D Q σ P B hb hK han hsmall hin i hji hi
  revert hji
  induction hi using Nat.decreasingInduction with
  | self =>
    intro _ z _
    refine ⟨Q K z, han z, fun x _ ↦ ⟨by simpa using hK, fun w hw ↦ ?_⟩⟩
    rw [towerNormalizerQuotient_self, hw]
  | of_succ i hi ih =>
    intro hji z hz
    let c := torusBlockCenter L (towerSize L N i) z
    let g := pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1)) c
    let e := pathEnd (Pi.single · 1) c
    have mem (y : ι → ZMod (towerSize L N (i + 1)))
        (hy : torusBlockIndex L (towerSize L N i) y = z) :
        towerIndex L N (i + 1) j y ∈ S := by
      rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hji, hy]
      exact hz
    have hc := mem c (torusBlockIndex_torusBlockCenter z)
    have he (n) (hn : n ∈ blockOffsets L) (γ) (hγ : γ ∈ F n) :
        towerIndex L N (i + 1) j (e γ) ∈ S := by
      apply mem
      obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 ((hF n).2 hγ)
      unfold e c
      rw [pathEnd_axialWord_of_nodup ho ho']
      exact torusBlockIndex_torusBlockCenter_add_sum z hn
    choose! f hf using ih (Nat.le_succ_of_le hji)
    obtain ⟨hs, hp, hB⟩ := hb i hji hi
    obtain ⟨ht, hq⟩ := hin i hji hi z hz
    let a := fun x (_ : ι → ℤ) γ ↦ unitaryConj (g γ) (f (e γ) x)
    have hfc (x) (hx : x ∈ D) : ‖f c x‖ ≤ r :=
      (norm_le_norm_sub_add _ (Q (i + 1) c x)).trans
        ((add_le_add ((hf c hc).2 x hx).1 le_rfl).trans
          ((add_comm _ _).trans_le (hsmall (i + 1) (by omega) hi _ hc x hx)))
    have hfa (n) (hn : n ∈ blockOffsets L) (γ) (hγ : γ ∈ F n) :
        AnalyticOnNhd ℂ (fun x ↦ a x n γ) D ∧
          ∀ x ∈ D, ‖a x n γ - f c x‖ ≤ P i + 2 * B (i + 1) := by
      have h := hf _ (he n hn γ hγ)
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · simp only [a, unitaryConj_apply]
        exact (analyticAt_const.mul (h.1 x hx)).mul analyticAt_const
      · let b := unitaryConj (g γ) (Q (i + 1) (e γ) x)
        have h₁ : ‖a x n γ - b‖ ≤ B (i + 1) := by
          unfold a b
          rw [← map_sub, norm_unitaryConj_apply]
          exact (h.2 x hx).1
        have h₂ : ‖b - Q (i + 1) c x‖ ≤ P i := (hq x hx).2 n hn γ hγ
        have h₃ := ((hf c hc).2 x hx).1
        linarith only [norm_sub_le_norm_sub_add_norm_sub (a x n γ) b (f c x),
          norm_sub_le_norm_sub_add_norm_sub b (Q (i + 1) c x) (f c x),
          norm_sub_rev (f c x) (Q (i + 1) c x), h₁, h₂, h₃]
    obtain ⟨u, hu, hu'⟩ := H hF (levelFieldN A L N K U (i + 1))
      (towerNewAverage F U W (i + 1)) z D (f c) a (σ i) (P i + 2 * B (i + 1))
      hs hp ht (hf _ hc).1 hfc hfa
    refine ⟨u, hu, fun x hx ↦ ⟨?_, fun w hw ↦ ?_⟩⟩
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (contourAverage F L (a x)) _).trans
        ((add_le_add (hu' x hx).1 ?_).trans ((add_comm _ _).trans_le hB))
      rw [(hq x hx).1]
      exact norm_contourAverage_unitaryConj_sub_le hF (fun _ γ ↦ g γ)
        (fun _ γ ↦ f (e γ) x) (fun _ γ ↦ Q (i + 1) (e γ) x)
        (fun n hn γ hγ ↦ ((hf _ (he n hn γ hγ)).2 x hx).1)
    · rw [towerNormalizerQuotient_succ F U w W hi]
      refine (hu' x hx).2 _ (((hf _ hc).2 x hx).2 w hw).symm fun n hn γ hγ ↦ ?_
      unfold a
      rw [exp_unitaryConj, ((hf _ (he n hn γ hγ)).2 x hx).2 w hw]
      rfl

end LatticeGauge
