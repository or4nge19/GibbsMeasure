/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.StripDecay
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Kernels on the discrete torus with seam-periodic symbols holomorphic on a strip

A symbol `K` on the complex box `R = {|Re w_τ| ≤ 1/2 + δ, |Im w_τ| ≤ κ}` that is holomorphic and
bounded by `M` there, and periodic across the seam (`K(w + e_σ) = K(w)` when
`|Re w_σ + 1/2| ≤ δ`), is the restriction of a `1`-periodic function holomorphic on
`|Im w_τ| < κ` (`UnitAddTorus.seamPeriodize`): integer shifts inside `R` do not change `K`
(`UnitAddTorus.seam_add_intCast`). Its kernel on the discrete torus `(ℤ/N)^ι`, sampled at the
representatives `p.valMinAbs / N ∈ (-1/2, 1/2]`, decays exponentially, uniformly in `N`
(`ZMod.norm_inv_pow_mul_sum_torusChar_mul_le_of_seam`):
`|N^{-d} ∑_p e_p(x) K(p / N)| ≤ M e^{π κ} (∑_l e^{-π κ ‖l‖}) e^{-π κ |x|}`.

This is `ZMod.norm_inv_pow_mul_sum_torusChar_mul_le_of_strip` for symbols given only on one
period: the zero alias of a blocked lattice symbol is singled out, so the symbol is periodic only
as a function on the box, not as written on all of `ℂ^ι`.
-/

@[expose] public section

open Complex Real Finset Function Filter Topology

namespace UnitAddTorus

section Seam

variable {ι : Type*} [Finite ι] [DecidableEq ι] {K : (ι → ℂ) → ℂ} {κ δ : ℝ}

omit [Finite ι] in
/-- Seam steps at a set of coordinates: `K(w + 1_s) = K(w)` when every coordinate in `s` is at the
seam. -/
theorem seam_add_indicator
    (hseam : ∀ w : ι → ℂ, (∀ τ, |(w τ).re| ≤ 1 / 2 + δ) → (∀ τ, |(w τ).im| ≤ κ) →
      ∀ σ, |(w σ).re + 1 / 2| ≤ δ → K (update w σ (w σ + 1)) = K w)
    {w : ι → ℂ} (hwr : ∀ τ, |(w τ).re| ≤ 1 / 2 + δ) (hwi : ∀ τ, |(w τ).im| ≤ κ) (s : Finset ι)
    (hs : ∀ τ ∈ s, |(w τ).re + 1 / 2| ≤ δ) :
    K (fun τ ↦ w τ + if τ ∈ s then 1 else 0) = K w := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert σ s hσ ih =>
    set w' : ι → ℂ := fun τ ↦ w τ + if τ ∈ s then 1 else 0 with hw'
    have hstep : (fun τ ↦ w τ + if τ ∈ insert σ s then 1 else 0) = update w' σ (w' σ + 1) := by
      funext τ
      by_cases hτ : τ = σ
      · subst hτ; simp [hw', hσ]
      · simp [hw', hτ]
    have hr : ∀ τ, |(w' τ).re| ≤ 1 / 2 + δ := fun τ ↦ by
      by_cases hτ : τ ∈ s
      · have h := abs_le.1 (hs τ (mem_insert_of_mem hτ))
        simp only [hw', hτ, ↓reduceIte, add_re, one_re]
        rw [abs_le]; constructor <;> linarith
      · simpa [hw', hτ] using hwr τ
    have hi : ∀ τ, |(w' τ).im| ≤ κ := fun τ ↦ by
      by_cases hτ : τ ∈ s <;> simpa [hw', hτ] using hwi τ
    rw [hstep, hseam w' hr hi σ (by simpa [hw', hσ] using hs σ (mem_insert_self σ s)),
      ih fun τ hτ ↦ hs τ (mem_insert_of_mem hτ)]

/-- **Integer shifts inside the box do not change a seam-periodic symbol**: if `w` and `w + j`,
`j ∈ ℤ^ι`, both lie in the box `|Re| ≤ 1/2 + δ`, `δ < 1/2`, then `K(w + j) = K(w)`. -/
theorem seam_add_intCast (hδ : δ < 1 / 2)
    (hseam : ∀ w : ι → ℂ, (∀ τ, |(w τ).re| ≤ 1 / 2 + δ) → (∀ τ, |(w τ).im| ≤ κ) →
      ∀ σ, |(w σ).re + 1 / 2| ≤ δ → K (update w σ (w σ + 1)) = K w)
    {w : ι → ℂ} (hwr : ∀ τ, |(w τ).re| ≤ 1 / 2 + δ) (hwi : ∀ τ, |(w τ).im| ≤ κ) (j : ι → ℤ)
    (hjr : ∀ τ, |(w τ).re + j τ| ≤ 1 / 2 + δ) :
    K (fun τ ↦ w τ + j τ) = K w := by
  have := Fintype.ofFinite ι
  have hj : ∀ τ, j τ = -1 ∨ j τ = 0 ∨ j τ = 1 := fun τ ↦ by
    have h1 := abs_le.1 (hwr τ)
    have h2 := abs_le.1 (hjr τ)
    have h3 : (j τ : ℝ) < 2 := by linarith
    have h4 : (-2 : ℝ) < j τ := by linarith
    have h5 : j τ < 2 := by exact_mod_cast h3
    have h6 : -2 < j τ := by exact_mod_cast h4
    omega
  set sm : Finset ι := univ.filter fun τ ↦ j τ = -1
  set sp : Finset ι := univ.filter fun τ ↦ j τ = 1
  set u : ι → ℂ := fun τ ↦ w τ - if τ ∈ sm then 1 else 0 with hu
  have hur : ∀ τ, |(u τ).re| ≤ 1 / 2 + δ := fun τ ↦ by
    by_cases hτ : τ ∈ sm
    · have : j τ = -1 := (mem_filter.1 hτ).2
      have h := hjr τ
      simp only [this, Int.cast_neg, Int.cast_one] at h
      simpa [hu, hτ, sub_eq_add_neg] using h
    · simpa [hu, hτ] using hwr τ
  have hui : ∀ τ, |(u τ).im| ≤ κ := fun τ ↦ by
    by_cases hτ : τ ∈ sm <;> simpa [hu, hτ] using hwi τ
  have hm : K (fun τ ↦ u τ + if τ ∈ sm then 1 else 0) = K u := by
    refine seam_add_indicator hseam hur hui sm fun τ hτ ↦ ?_
    have hjτ : j τ = -1 := (mem_filter.1 hτ).2
    have h1 := abs_le.1 (hwr τ)
    have h2 := hjr τ
    simp only [hjτ, Int.cast_neg, Int.cast_one] at h2
    have h2' := abs_le.1 h2
    simp only [hu, hτ, ↓reduceIte, sub_re, one_re]
    rw [abs_le]; constructor <;> linarith
  have hp : K (fun τ ↦ u τ + if τ ∈ sp then 1 else 0) = K u := by
    refine seam_add_indicator hseam hur hui sp fun τ hτ ↦ ?_
    have hjτ : j τ = 1 := (mem_filter.1 hτ).2
    have hτm : τ ∉ sm := fun h ↦ by
      have := (mem_filter.1 h).2
      omega
    have h1 := abs_le.1 (hwr τ)
    have h2 := hjr τ
    simp only [hjτ, Int.cast_one] at h2
    have h2' := abs_le.1 h2
    simp only [hu, hτm, ↓reduceIte, sub_zero]
    rw [abs_le]; constructor <;> linarith
  have e1 : (fun τ ↦ u τ + if τ ∈ sm then 1 else 0) = w := by
    funext τ
    simp only [hu]
    split_ifs <;> ring
  have e2 : (fun τ ↦ u τ + if τ ∈ sp then 1 else 0) = fun τ ↦ w τ + j τ := by
    funext τ
    simp only [hu, sm, sp, mem_filter, mem_univ, true_and]
    rcases hj τ with h | h | h <;> simp [h, sub_eq_add_neg]
  rw [← e2, hp, ← hm, e1]

variable (K) in
/-- **The `1`-periodisation in the real parts**: `w ↦ K(w - round (Re w))`. -/
noncomputable def seamPeriodize (w : ι → ℂ) : ℂ :=
  K fun τ ↦ w τ - round (w τ).re

omit [Finite ι] [DecidableEq ι] in
theorem seamPeriodize_add_intCast (w : ι → ℂ) (j : ι → ℤ) :
    seamPeriodize K (fun τ ↦ w τ + j τ) = seamPeriodize K w := by
  simp only [seamPeriodize]
  congr 1
  funext τ
  rw [add_re, intCast_re, round_add_intCast]
  push_cast
  ring

theorem abs_re_sub_round_le {w : ℂ} (hw : |w.re| ≤ 1 / 2 + δ) :
    |(w - round w.re).re| ≤ 1 / 2 + δ := by
  rw [sub_re, intCast_re]
  by_cases h0 : round w.re = 0
  · rw [h0, Int.cast_zero, sub_zero]; exact hw
  · have h1 : ¬ w.re ∈ Set.Ico (-(1 / 2)) (1 / 2) := fun h ↦ h0 (round_eq_zero_iff.2 h)
    have h2 : 1 / 2 ≤ |w.re| := by
      rw [Set.mem_Ico, not_and_or, not_le, not_lt] at h1
      rcases h1 with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h
    linarith [abs_sub_round w.re]

/-- **The periodisation agrees with `K` on the box.** -/
theorem seamPeriodize_eq (hδ : δ < 1 / 2)
    (hseam : ∀ w : ι → ℂ, (∀ τ, |(w τ).re| ≤ 1 / 2 + δ) → (∀ τ, |(w τ).im| ≤ κ) →
      ∀ σ, |(w σ).re + 1 / 2| ≤ δ → K (update w σ (w σ + 1)) = K w)
    {w : ι → ℂ} (hwr : ∀ τ, |(w τ).re| ≤ 1 / 2 + δ) (hwi : ∀ τ, |(w τ).im| ≤ κ) :
    seamPeriodize K w = K w := by
  have h := seam_add_intCast hδ hseam (w := fun τ ↦ w τ - round (w τ).re)
    (fun τ ↦ abs_re_sub_round_le (hwr τ)) (fun τ ↦ by simpa using hwi τ)
    (fun τ ↦ round (w τ).re) (fun τ ↦ by simpa using hwr τ)
  simp only [sub_add_cancel] at h
  exact h.symm

/-- Near a point of `|Im| < κ` the periodisation is `K` shifted by a fixed integer vector. -/
theorem seamPeriodize_eventuallyEq (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hseam : ∀ w : ι → ℂ, (∀ τ, |(w τ).re| ≤ 1 / 2 + δ) → (∀ τ, |(w τ).im| ≤ κ) →
      ∀ σ, |(w σ).re + 1 / 2| ≤ δ → K (update w σ (w σ + 1)) = K w)
    {v : ι → ℂ} (hv : ∀ τ, |(v τ).im| < κ) :
    seamPeriodize K =ᶠ[𝓝 v] fun u ↦ K fun τ ↦ u τ - round (v τ).re := by
  have hev : ∀ᶠ u in 𝓝 v, ∀ τ, ‖u τ - v τ‖ < min δ (κ - |(v τ).im|) := by
    refine eventually_all.2 fun τ ↦ ?_
    have hc : Continuous fun u : ι → ℂ ↦ ‖u τ - v τ‖ :=
      ((continuous_apply τ).sub continuous_const).norm
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    simp only [sub_self, norm_zero]
    exact lt_min hδ0 (by linarith [hv τ])
  filter_upwards [hev] with u hu
  set w : ι → ℂ := fun τ ↦ u τ - round (v τ).re with hw
  have hre : ∀ τ, |(w τ).re| ≤ 1 / 2 + δ := fun τ ↦ by
    have h1 := (abs_re_le_norm (u τ - v τ)).trans (hu τ).le
    have h2 := abs_sub_round (v τ).re
    simp only [hw, sub_re, intCast_re]
    calc |(u τ).re - round (v τ).re| = |((u τ - v τ).re) + ((v τ).re - round (v τ).re)| := by
          rw [sub_re]; ring_nf
      _ ≤ |(u τ - v τ).re| + |(v τ).re - round (v τ).re| := abs_add_le _ _
      _ ≤ 1 / 2 + δ := by linarith [min_le_left δ (κ - |(v τ).im|)]
  have him : ∀ τ, |(w τ).im| ≤ κ := fun τ ↦ by
    have h1 := (abs_im_le_norm (u τ - v τ)).trans (hu τ).le
    have h2 : |(u τ).im| ≤ |(u τ - v τ).im| + |(v τ).im| := by
      rw [sub_im]
      calc |(u τ).im| = |((u τ).im - (v τ).im) + (v τ).im| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    simp only [hw, sub_im, intCast_im, sub_zero]
    linarith [min_le_right δ (κ - |(v τ).im|)]
  have hshift : u = fun τ ↦ w τ + ((round (v τ).re : ℤ) : ℂ) := by
    funext τ; simp [hw]
  change seamPeriodize K u = K w
  rw [hshift, seamPeriodize_add_intCast, seamPeriodize_eq hδ hseam hre him]


variable (K) in
theorem differentiableAt_seamPeriodize {M : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hK : ∀ w : ι → ℂ, (∀ τ, |(w τ).re| ≤ 1 / 2 + δ) → (∀ τ, |(w τ).im| ≤ κ) →
      DifferentiableAt ℂ K w ∧ ‖K w‖ ≤ M ∧
        ∀ σ, |(w σ).re + 1 / 2| ≤ δ → K (update w σ (w σ + 1)) = K w)
    {v : ι → ℂ} (hv : ∀ τ, |(v τ).im| < κ) : DifferentiableAt ℂ (seamPeriodize K) v := by
  have := Fintype.ofFinite ι
  have hseam := fun w hr hi ↦ (hK w hr hi).2.2
  have hw : DifferentiableAt ℂ K fun τ ↦ v τ - round (v τ).re := by
    refine (hK _ (fun τ ↦ ?_) (fun τ ↦ by simpa using (hv τ).le)).1
    have := abs_sub_round (v τ).re
    simp only [sub_re, intCast_re]
    linarith
  have hc : DifferentiableAt ℂ (fun u : ι → ℂ ↦ fun τ ↦ u τ - round (v τ).re) v :=
    differentiableAt_pi.2 fun τ ↦ (differentiableAt_apply τ v).sub_const _
  exact (hw.comp v hc).congr_of_eventuallyEq
    (seamPeriodize_eventuallyEq hδ0 hδ hseam hv)

omit [Finite ι] [DecidableEq ι] in
theorem norm_seamPeriodize_le {M : ℝ}
    (hK : ∀ w : ι → ℂ, (∀ τ, |(w τ).re| ≤ 1 / 2 + δ) → (∀ τ, |(w τ).im| ≤ κ) → ‖K w‖ ≤ M)
    (hδ0 : 0 ≤ δ) {v : ι → ℂ} (hv : ∀ τ, |(v τ).im| ≤ κ) : ‖seamPeriodize K v‖ ≤ M := by
  refine hK _ (fun τ ↦ ?_) (fun τ ↦ by simpa using hv τ)
  have := abs_sub_round (v τ).re
  simp only [sub_re, intCast_re]
  linarith

end Seam

end UnitAddTorus

namespace ZMod

open UnitAddTorus

variable {N : ℕ} [NeZero N]

theorem abs_valMinAbs_div_le (x : ZMod N) : |(x.valMinAbs : ℝ) / N| ≤ 1 / 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h := two_mul_abs_valMinAbs_le x
  have h' : 2 * |(x.valMinAbs : ℝ)| ≤ N := by exact_mod_cast h
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
  linarith

theorem toUnitAddTorus_eq_coe {ι : Type*} (p : ι → ZMod N) :
    toUnitAddTorus p = fun τ ↦ ((((p τ).valMinAbs : ℝ) / N : ℝ) : UnitAddCircle) := by
  funext τ
  rw [toUnitAddTorus_apply]
  conv_lhs => rw [← coe_valMinAbs (p τ)]
  rw [toAddCircle_intCast]

/-- **Kernel decay for seam-periodic symbols**, on `(ℤ/N)^{d+1}`. -/
theorem norm_inv_pow_mul_sum_torusChar_mul_le_of_seam_fin {d : ℕ}
    {K : (Fin (d + 1) → ℂ) → ℂ} {κ δ M : ℝ} (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hK : ∀ w : Fin (d + 1) → ℂ, (∀ τ, |(w τ).re| ≤ 1 / 2 + δ) → (∀ τ, |(w τ).im| ≤ κ) →
      DifferentiableAt ℂ K w ∧ ‖K w‖ ≤ M ∧
        ∀ σ, |(w σ).re + 1 / 2| ≤ δ → K (update w σ (w σ + 1)) = K w)
    (x : Fin (d + 1) → ZMod N) :
    ‖((N : ℂ) ^ (d + 1))⁻¹ * ∑ p : Fin (d + 1) → ZMod N, torusChar N p x *
        K (fun τ ↦ ((p τ).valMinAbs : ℂ) / N)‖ ≤
      M * (rexp (π * κ) * ∑' l : Fin (d + 1) → ℤ, rexp (-(π * κ * ‖l‖))) *
        rexp (-(π * κ * ‖fun τ ↦ (x τ).valMinAbs‖)) := by
  have hseam := fun w hr hi ↦ (hK w hr hi).2.2
  set Kp := seamPeriodize K
  have hdiff : ∀ v : Fin (d + 1) → ℂ, (∀ τ, |(v τ).im| < κ) → DifferentiableAt ℂ Kp v :=
    fun v hv ↦ differentiableAt_seamPeriodize K hδ0 hδ hK hv
  have hbd : ∀ v : Fin (d + 1) → ℂ, (∀ τ, |(v τ).im| ≤ κ) → ‖Kp v‖ ≤ M :=
    fun v hv ↦ norm_seamPeriodize_le (fun w hr hi ↦ (hK w hr hi).2.1) hδ0.le hv
  -- the continuous function on the real points and its descent to the torus
  set g0 : (Fin (d + 1) → ℝ) → ℂ := fun y ↦ Kp fun τ ↦ (y τ : ℂ)
  have hg0 : Continuous g0 := by
    have he : g0 = Kp ∘ fun y : Fin (d + 1) → ℝ ↦ fun τ ↦ (y τ : ℂ) := rfl
    have hc : Continuous fun y : Fin (d + 1) → ℝ ↦ fun τ ↦ (y τ : ℂ) :=
      continuous_pi fun τ ↦ continuous_ofReal.comp (continuous_apply τ)
    refine continuous_iff_continuousAt.2 fun y ↦ ?_
    rw [he]
    exact ((hdiff _ fun τ ↦ by simpa using hκ).continuousAt).comp hc.continuousAt
  set π' : C(Fin (d + 1) → ℝ, UnitAddTorus (Fin (d + 1))) :=
    ⟨fun y τ ↦ (y τ : UnitAddCircle),
      continuous_pi fun τ ↦ continuous_quotient_mk'.comp (continuous_apply τ)⟩
  have hq : Topology.IsQuotientMap π' :=
    (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  have hfac : FactorsThrough (⟨g0, hg0⟩ : C(Fin (d + 1) → ℝ, ℂ)) π' := by
    intro a b hab
    have hk : ∀ τ, ∃ k : ℤ, b τ = a τ + k := fun τ ↦ by
      have h := congrFun hab τ
      change (a τ : UnitAddCircle) = b τ at h
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
      obtain ⟨k, hk⟩ := h
      exact ⟨-k, by rw [zsmul_one] at hk; push_cast; linarith⟩
    choose k hk using hk
    change g0 a = g0 b
    simp only [g0]
    rw [show (fun τ ↦ (b τ : ℂ)) = fun τ ↦ (a τ : ℂ) + (k τ : ℂ) by
      funext τ; rw [hk τ]; push_cast; ring]
    exact (seamPeriodize_add_intCast _ _).symm
  set G : C(UnitAddTorus (Fin (d + 1)), ℂ) := hq.lift ⟨g0, hg0⟩ hfac
  have hG : ∀ y, G (π' y) = g0 y := fun y ↦
    DFunLike.congr_fun (hq.lift_comp ⟨g0, hg0⟩ hfac) y
  -- the slices
  set F : Fin (d + 1) → (Fin d → ℝ) → ℂ → ℂ :=
    fun μ y z ↦ Kp (Fin.insertNth (α := fun _ ↦ ℂ) μ z fun j ↦ (y j : ℂ))
  have hF : ∀ μ (y : Fin d → ℝ) (t : ℝ),
      G (Fin.insertNth μ (t : UnitAddCircle) fun j ↦ (y j : UnitAddCircle)) = F μ y t := by
    intro μ y t
    have h1 : (Fin.insertNth μ (t : UnitAddCircle) fun j ↦ (y j : UnitAddCircle)) =
        π' (Fin.insertNth (α := fun _ ↦ ℝ) μ t y) := by
      funext i
      refine Fin.succAboveCases μ ?_ (fun j ↦ ?_) i
      · simp [π']
      · simp [π']
    have h2 : (fun τ ↦ ((Fin.insertNth (α := fun _ ↦ ℝ) μ t y τ : ℝ) : ℂ)) =
        Fin.insertNth (α := fun _ ↦ ℂ) μ (t : ℂ) fun j ↦ (y j : ℂ) := by
      funext i
      refine Fin.succAboveCases μ ?_ (fun j ↦ ?_) i
      · simp
      · simp
    rw [h1, hG]
    simp only [g0, F, h2]
  have hper : ∀ μ y z, F μ y (z + 1) = F μ y z := by
    intro μ y z
    simp only [F]
    have h : Fin.insertNth (α := fun _ ↦ ℂ) μ (z + 1) (fun j ↦ (y j : ℂ)) = fun τ ↦
        Fin.insertNth (α := fun _ ↦ ℂ) μ z (fun j ↦ (y j : ℂ)) τ +
          ((Pi.single μ 1 : Fin (d + 1) → ℤ) τ : ℂ) := by
      funext i
      refine Fin.succAboveCases μ ?_ (fun j ↦ ?_) i
      · simp
      · simp [Fin.succAbove_ne]
    rw [h]
    exact seamPeriodize_add_intCast _ _
  have hd : ∀ μ y, DifferentiableOn ℂ (F μ y) {z | |z.im| ≤ κ / 2} := by
    intro μ y z hz
    have hz' : |z.im| ≤ κ / 2 := hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have h1 : DifferentiableAt ℂ Kp (Fin.insertNth (α := fun _ ↦ ℂ) μ z fun j ↦ (y j : ℂ)) := by
      refine hdiff _ fun i ↦ ?_
      refine Fin.succAboveCases μ ?_ (fun j ↦ ?_) i
      · simp only [Fin.insertNth_apply_same]; linarith
      · simpa using hκ
    have h2 : (fun w ↦ Fin.insertNth (α := fun _ ↦ ℂ) μ w fun j ↦ (y j : ℂ)) =
        update (Fin.insertNth (α := fun _ ↦ ℂ) μ 0 fun j ↦ (y j : ℂ)) μ := by
      funext w
      rw [Fin.update_insertNth]
    have h3 : DifferentiableAt ℂ
        (fun w ↦ Fin.insertNth (α := fun _ ↦ ℂ) μ w fun j ↦ (y j : ℂ)) z := by
      rw [h2]
      exact (hasFDerivAt_update (𝕜 := ℂ) (E := fun _ : Fin (d + 1) ↦ ℂ)
        (Fin.insertNth (α := fun _ ↦ ℂ) μ 0 fun j ↦ (y j : ℂ)) (i := μ) z).differentiableAt
    have h4 : F μ y = Kp ∘ fun w ↦ Fin.insertNth (α := fun _ ↦ ℂ) μ w fun j ↦ (y j : ℂ) := rfl
    rw [h4]
    exact h1.comp z h3
  have hM : ∀ μ y z, |z.im| ≤ κ / 2 → ‖F μ y z‖ ≤ M := by
    intro μ y z hz
    refine hbd _ fun i ↦ ?_
    refine Fin.succAboveCases μ ?_ (fun j ↦ ?_) i
    · simp only [Fin.insertNth_apply_same]; linarith
    · simpa using hκ.le
  have h := norm_inv_pow_mul_sum_torusChar_mul_le_of_strip G (half_pos hκ) hF hper hd hM x
  have hval : ∀ p : Fin (d + 1) → ZMod N, G (toUnitAddTorus p) =
      K fun τ ↦ ((p τ).valMinAbs : ℂ) / N := fun p ↦ by
    rw [toUnitAddTorus_eq_coe, show (fun τ ↦ ((((p τ).valMinAbs : ℝ) / N : ℝ) : UnitAddCircle)) =
      π' fun τ ↦ ((p τ).valMinAbs : ℝ) / N from rfl, hG]
    simp only [g0]
    change seamPeriodize K _ = _
    rw [seamPeriodize_eq hδ hseam]
    · congr 1
      funext τ
      push_cast
      rfl
    · intro τ
      have := abs_valMinAbs_div_le (p τ)
      simp only [Complex.ofReal_re]
      linarith
    · intro τ
      simpa using hκ.le
  simp only [hval] at h
  rwa [show 2 * π * (κ / 2) = π * κ by ring] at h

theorem norm_comp_equiv_eq {α β E : Type*} [Fintype α] [Fintype β] [SeminormedAddCommGroup E]
    (f : β → E) (e : α ≃ β) : ‖f ∘ e‖ = ‖f‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a ↦ norm_le_pi_norm f (e a))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b ↦ by
      simpa using norm_le_pi_norm (f ∘ e) (e.symm b))

/-- **Kernel decay for seam-periodic symbols holomorphic on a strip**: if `K` is holomorphic and
bounded by `M` on `|Re w_τ| ≤ 1/2 + δ`, `|Im w_τ| ≤ κ` (`0 < δ < 1/2`) and periodic across the
seam there, then, uniformly in `N`,
`|N^{-d} ∑_p e_p(x) K(p.valMinAbs / N)| ≤ M e^{πκ} (∑_l e^{-πκ‖l‖}) e^{-πκ |x|}`. -/
theorem norm_inv_pow_mul_sum_torusChar_mul_le_of_seam {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : (ι → ℂ) → ℂ} {κ δ M : ℝ} (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hK : ∀ w : ι → ℂ, (∀ τ, |(w τ).re| ≤ 1 / 2 + δ) → (∀ τ, |(w τ).im| ≤ κ) →
      DifferentiableAt ℂ K w ∧ ‖K w‖ ≤ M ∧
        ∀ σ, |(w σ).re + 1 / 2| ≤ δ → K (update w σ (w σ + 1)) = K w)
    (x : ι → ZMod N) :
    ‖((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p : ι → ZMod N, torusChar N p x *
        K (fun τ ↦ ((p τ).valMinAbs : ℂ) / N)‖ ≤
      M * (rexp (π * κ) * ∑' l : ι → ℤ, rexp (-(π * κ * ‖l‖))) *
        rexp (-(π * κ * ‖fun τ ↦ (x τ).valMinAbs‖)) := by
  rcases hcard : Fintype.card ι with _ | d
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    have hw := (hK (fun τ ↦ isEmptyElim τ) (fun τ ↦ isEmptyElim τ)
      (fun τ ↦ isEmptyElim τ)).2.1
    have hM : 0 ≤ M := (norm_nonneg _).trans hw
    have hsum : ∑ p : ι → ZMod N, torusChar N p x * K (fun τ ↦ ((p τ).valMinAbs : ℂ) / N) =
        K (fun τ ↦ isEmptyElim τ) := by
      rw [Fintype.sum_unique]
      simp only [torusChar, univ_eq_empty, prod_empty, one_mul]
      congr 1
      funext τ
      exact isEmptyElim τ
    have h0 : ∀ l : ι → ℤ, ‖l‖ = 0 := fun l ↦ by rw [Subsingleton.elim l 0, norm_zero]
    have htsum : ∑' l : ι → ℤ, rexp (-(π * κ * ‖l‖)) = 1 := by
      rw [tsum_eq_single (fun τ ↦ isEmptyElim τ) fun l hl ↦ (hl (Subsingleton.elim _ _)).elim]
      simp [h0]
    rw [hsum, pow_zero, inv_one, one_mul, htsum, mul_one,
      h0,
      mul_zero, neg_zero, Real.exp_zero, mul_one]
    calc ‖K fun τ ↦ isEmptyElim τ‖ ≤ M := hw
      _ ≤ M * rexp (π * κ) := le_mul_of_one_le_right hM (Real.one_le_exp (by positivity))
  set e : ι ≃ Fin (d + 1) := Fintype.equivFinOfCardEq hcard
  set K' : (Fin (d + 1) → ℂ) → ℂ := fun v ↦ K (v ∘ e)
  have hK' : ∀ v : Fin (d + 1) → ℂ, (∀ τ, |(v τ).re| ≤ 1 / 2 + δ) → (∀ τ, |(v τ).im| ≤ κ) →
      DifferentiableAt ℂ K' v ∧ ‖K' v‖ ≤ M ∧
        ∀ σ, |(v σ).re + 1 / 2| ≤ δ → K' (update v σ (v σ + 1)) = K' v := by
    intro v hvr hvi
    obtain ⟨hd, hb, hs⟩ := hK (v ∘ e) (fun τ ↦ hvr (e τ)) (fun τ ↦ hvi (e τ))
    refine ⟨?_, hb, fun σ hσ ↦ ?_⟩
    · have hc : DifferentiableAt ℂ (fun u : Fin (d + 1) → ℂ ↦ u ∘ e) v :=
        differentiableAt_pi.2 fun τ ↦ differentiableAt_apply (e τ) v
      exact hd.comp v hc
    · simp only [K']
      rw [update_comp_equiv]
      have h := hs (e.symm σ) (by simpa using hσ)
      simpa using h
  have h := norm_inv_pow_mul_sum_torusChar_mul_le_of_seam_fin hκ hδ0 hδ hK' (x ∘ e.symm)
  have hsum : ∑ p : Fin (d + 1) → ZMod N, torusChar N p (x ∘ e.symm) *
      K' (fun τ ↦ ((p τ).valMinAbs : ℂ) / N) =
      ∑ p : ι → ZMod N, torusChar N p x * K (fun τ ↦ ((p τ).valMinAbs : ℂ) / N) := by
    refine (Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ fun p ↦ ?_).symm
    simp only [K', torusChar, Equiv.arrowCongr_apply, Equiv.coe_refl, comp_apply, id_eq]
    congr 1
    · exact (Fintype.prod_equiv e.symm _ _ fun j ↦ rfl).symm
    · congr 1
      funext τ
      simp
  have hnorm : ‖fun τ ↦ ((x ∘ e.symm) τ).valMinAbs‖ = ‖fun τ ↦ (x τ).valMinAbs‖ :=
    norm_comp_equiv_eq (fun τ ↦ (x τ).valMinAbs) e.symm
  have htsum : ∑' l : Fin (d + 1) → ℤ, rexp (-(π * κ * ‖l‖)) =
      ∑' l : ι → ℤ, rexp (-(π * κ * ‖l‖)) := by
    refine (Equiv.tsum_eq (Equiv.arrowCongr e (Equiv.refl ℤ)) _).symm.trans ?_
    refine tsum_congr fun l ↦ ?_
    rw [show (e.arrowCongr (Equiv.refl ℤ)) l = l ∘ e.symm from funext fun j ↦ rfl,
      norm_comp_equiv_eq]
  rw [hsum, hnorm, htsum] at h
  exact h

end ZMod
