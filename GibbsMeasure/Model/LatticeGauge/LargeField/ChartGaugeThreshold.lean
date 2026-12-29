/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauPerturbedFrame

/-!
# Small data for the normalised Landau equation

A single threshold suffices for an interval of radii. Applied at the largest radius
and at a constant multiple of the size of the data, the two uniqueness statements give
a linear response bound in the larger ball.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge.Multiscale

/-- Uniform smallness for the Neumann series, the contraction and the invariant ball.
The three data sizes are bounded by `η α`. The normaliser Lipschitz constant is bounded
by `η`, and the source Lipschitz constant by `A (x + 2 B α)`. -/
theorem exists_threshold_normalisedLandauStep {ρ cG cP cH A B P ℓV : ℝ} (hρ : 0 < ρ)
    (hcG : 0 ≤ cG) (hcP : 0 ≤ cP) (hcH : 0 ≤ cH) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hP : 0 ≤ P) (hV : 0 ≤ ℓV) :
    ∃ η > 0, ∀ α x r f ℓr : ℝ, 0 ≤ α → α ≤ η → 0 ≤ x → x ≤ η * α →
      0 ≤ r → r ≤ η * α → 0 ≤ f → f ≤ η * α → 0 ≤ ℓr → ℓr ≤ η →
      let T := x + 2 * B * α
      let ℓa := A * T
      let v := ℓV * α
      let br := r + ℓr * α
      let ba := P * x + ℓa * α
      T ≤ ρ ∧ cP ^ 2 * v ≤ 1 / 2 ∧
      cH * ℓr + cG * (2 * (cP * (cH * ℓr + v * cH * ℓr + ℓV * cH * br + ℓa)) +
        4 * (cP ^ 2 * ℓV) * (f + cP * (cH * br + v * cH * br + ba))) ≤ 1 / 2 ∧
      cH * br + cG * (2 * (f + cP * (cH * br + v * cH * br + ba))) ≤ α := by
  let t (a : ℝ) := a * a + 2 * B * a
  let d (a : ℝ) := a + a
  let z (a : ℝ) := a + cP * (cH * d a + ℓV * a * cH * d a + (P * a + A * t a))
  let m (a : ℝ) := cH * d a + cG * (2 * z a)
  let k (a : ℝ) := cH * a + cG * (2 * (cP * (cH * a + ℓV * a * cH * a +
    ℓV * cH * (d a * a) + A * t a)) + 4 * (cP ^ 2 * ℓV) * (z a * a))
  have small (g : ℝ → ℝ) (hg : Continuous g) (h0 : g 0 = 0) (b : ℝ) (hb : 0 < b) :
      ∀ᶠ a in 𝓝[>] (0 : ℝ), g a < b :=
    (hg.continuousWithinAt : ContinuousWithinAt g (Set.Ioi 0) 0).eventually
      (gt_mem_nhds (h0.trans_lt hb))
  obtain ⟨η, hη, ht, hn, hk, hm⟩ : ∃ η > 0, t η < ρ ∧ cP ^ 2 * (ℓV * η) < 1 / 2 ∧
      k η < 1 / 2 ∧ m η < 1 := by
    refine Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
    filter_upwards [self_mem_nhdsWithin, small t (by unfold t; fun_prop) (by simp [t]) ρ hρ,
      small (fun a ↦ cP ^ 2 * (ℓV * a)) (by fun_prop) (by simp) (1 / 2) (by norm_num),
      small k (by unfold k z d t; fun_prop) (by simp [k, t, d]) (1 / 2) (by norm_num),
      small m (by unfold m z d t; fun_prop) (by simp [m, z, t, d]) 1 one_pos]
      with a ha h₁ h₂ h₃ h₄
    exact ⟨ha, h₁, h₂, h₃, h₄⟩
  refine ⟨η, hη, ?_⟩
  intro α x r f ℓr hα hαη hx hxη hr hrη hf hfη hℓr hℓη T ℓa v br ba
  have ht₀ : 0 ≤ t η := by unfold t; positivity
  have hd₀ : 0 ≤ d η := by unfold d; positivity
  have hz₀ : 0 ≤ z η := by unfold z; positivity
  have hT : T ≤ t η := by
    unfold T t
    exact add_le_add (hxη.trans (by gcongr)) (by gcongr)
  have ha : ℓa ≤ A * t η := mul_le_mul_of_nonneg_left hT hA
  have hv : v ≤ ℓV * η := mul_le_mul_of_nonneg_left hαη hV
  have hbr : br ≤ d η * α := by
    unfold br d
    rw [add_mul]
    exact add_le_add hrη (mul_le_mul_of_nonneg_right hℓη hα)
  have hba : ba ≤ (P * η + A * t η) * α := by
    unfold ba
    rw [add_mul, mul_assoc P]
    exact add_le_add (mul_le_mul_of_nonneg_left hxη hP) (mul_le_mul_of_nonneg_right ha hα)
  have hv₀ : 0 ≤ v := by unfold v; positivity
  have hbr₀ : 0 ≤ br := by unfold br; positivity
  have hz : f + cP * (cH * br + v * cH * br + ba) ≤ z η * α := by
    unfold z
    rw [add_mul, mul_assoc cP, add_mul, add_mul, mul_assoc cH, mul_assoc (ℓV * η * cH)]
    exact add_le_add hfη (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hbr hcH)
        (mul_le_mul (mul_le_mul_of_nonneg_right hv hcH) hbr hbr₀ (by positivity))) hba) hcP)
  refine ⟨hT.trans ht.le, (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans hn.le,
    le_trans ?_ hk.le, le_trans ?_ (mul_le_of_le_one_left hα hm.le)⟩
  · have hb := hbr.trans (mul_le_mul_of_nonneg_left hαη hd₀)
    have hZ := hz.trans (mul_le_mul_of_nonneg_left hαη hz₀)
    unfold k
    gcongr
  · unfold m
    rw [add_mul, mul_assoc cH, mul_assoc cG, mul_assoc (2 : ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left hbr hcH)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz zero_le_two) hcG)

end LatticeGauge.Multiscale
