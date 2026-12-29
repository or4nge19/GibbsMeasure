/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The identity theorem from a real box, for complex differentiable functions

A function of several complex variables, complex differentiable on a product `∏ᵢ Uᵢ` of open
preconnected sets and constant on a real box `∏ᵢ (-aᵢ, aᵢ) ⊆ ∏ᵢ Uᵢ`, is constant on `∏ᵢ Uᵢ`
(`DifferentiableOn.eq_of_forall_real`). This is the companion of
`AnalyticOnNhd.eq_of_forall_real` under complex differentiability on a set instead of
analyticity at each point (which in several variables would need Hartogs' theorem). The proof
only uses one-variable slices: with the coordinates after the `k`-th real, the function of the
`k`-th coordinate is complex differentiable on the open set `U_k`, hence analytic there
(`DifferentiableOn.analyticOnNhd`), and constant on a real interval accumulating at `0`; the
one-variable identity theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`) makes it
constant on the preconnected `U_k`.
-/

@[expose] public section

open Set Filter Topology

namespace DifferentiableOn

/-- **The identity theorem from a real box**: a function complex differentiable on `∏ᵢ Uᵢ`, `Uᵢ`
open and preconnected, with `F = c` on the real box `∏ᵢ (-aᵢ, aᵢ) ⊆ ∏ᵢ Uᵢ`, is `c` on `∏ᵢ Uᵢ`. -/
theorem eq_of_forall_real {n : ℕ} {U : Fin n → Set ℂ} (hUo : ∀ i, IsOpen (U i))
    (hUc : ∀ i, IsPreconnected (U i)) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (haU : ∀ i, ∀ t : ℝ, |t| < a i → (t : ℂ) ∈ U i) {F : (Fin n → ℂ) → ℂ} {c : ℂ}
    (hF : DifferentiableOn ℂ F (univ.pi U))
    (hreal : ∀ x : Fin n → ℝ, (∀ i, |x i| < a i) → F (fun i ↦ (x i : ℂ)) = c) :
    ∀ z ∈ univ.pi U, F z = c := by
  have key : ∀ k : ℕ, ∀ z ∈ univ.pi U,
      (∀ i : Fin n, k ≤ i.val → ∃ t : ℝ, |t| < a i ∧ z i = t) → F z = c := by
    intro k
    induction k with
    | zero =>
      intro z _ hz
      choose t ht using fun i ↦ hz i (Nat.zero_le _)
      have hzt : z = fun i ↦ (t i : ℂ) := funext fun i ↦ (ht i).2
      rw [hzt]
      exact hreal t fun i ↦ (ht i).1
    | succ k ih =>
      intro z hzU hz
      by_cases hk : k < n
      · set j : Fin n := ⟨k, hk⟩ with hj
        have hmaps : MapsTo (fun t ↦ Function.update z j t) (U j) (univ.pi U) := by
          intro t ht i _
          dsimp only
          by_cases hij : i = j
          · subst hij
            simpa using ht
          · rw [Function.update_of_ne hij]
            exact hzU i (mem_univ i)
        have hupd : Differentiable ℂ (fun t : ℂ ↦ Function.update z j t) := fun t ↦
          (hasFDerivAt_update (𝕜 := ℂ) z t).differentiableAt
        have hg : AnalyticOnNhd ℂ (fun t ↦ F (Function.update z j t)) (U j) :=
          (hF.comp hupd.differentiableOn hmaps).analyticOnNhd (hUo j)
        have hreal' : ∀ t : ℝ, |t| < a j → F (Function.update z j t) = c := fun t ht ↦ by
          refine ih _ (hmaps (haU j t ht)) fun i hi ↦ ?_
          by_cases hij : i = j
          · subst hij
            exact ⟨t, ht, by simp⟩
          · rw [Function.update_of_ne hij]
            refine hz i ?_
            have hne : i.val ≠ k := fun h ↦ hij (Fin.ext h)
            omega
        have h0 : (0 : ℂ) ∈ U j := by
          simpa using haU j 0 (by simpa using ha j)
        have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), F (Function.update z j t) = c := by
          have htend : Tendsto (fun m : ℕ ↦ ((a j / (m + 2) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m ↦ ?_⟩
            · have h : Tendsto (fun m : ℕ ↦ a j / ((m : ℝ) + 2)) atTop (𝓝 0) := by
                have := (tendsto_const_div_atTop_nhds_zero_nat (a j)).comp
                  (tendsto_add_atTop_nat 2)
                simpa [Function.comp_def] using this
              have := (Complex.continuous_ofReal.tendsto 0).comp h
              simpa [Function.comp_def] using this
            · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
              exact (div_pos (ha j) (by positivity)).ne'
          refine htend.frequently (Eventually.frequently (Eventually.of_forall fun m ↦ ?_))
          refine hreal' _ ?_
          rw [abs_of_pos (div_pos (ha j) (by positivity))]
          exact div_lt_self (ha j) (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
        have heq := hg.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const (hUc j) h0
          hfreq (hzU j (mem_univ j))
        simpa using heq
      · exact ih z hzU fun i hi ↦ absurd hi (by omega)
  exact fun z hz ↦ key n z hz fun i hi ↦ absurd hi (by omega)

end DifferentiableOn
